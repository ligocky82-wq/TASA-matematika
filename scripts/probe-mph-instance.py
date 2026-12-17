"""Isolated MPH_H instance experiment. Intended only for a disposable CI checkout."""
import csv
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

BASE = "21752d725d497ec3ebcdffaf97b0921b652140ac"
SRC = Path("TASA/MetaPellHistory.lean")
OLD = "def MPH_H (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := MPH_P^n-1"
SIG = "def MPH_H_experimental (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :="
VARIANTS = {
    "local-commring": SIG + "\n  letI : CommRing ℤ := Int.instCommRing\n  MPH_P^n-1",
    "local-ring-semiring": SIG + "\n  letI : CommRing ℤ := Int.instCommRing\n  letI : Ring ℤ := Int.instRing\n  letI : Semiring ℤ := Int.instSemiring\n  MPH_P^n-1",
    "scoped-no-normed-ring": "attribute [-instance] Int.instNormedCommRing in\n" + SIG + " MPH_P^n-1",
    "scoped-no-normed-ring-local-commring": "attribute [-instance] Int.instNormedCommRing in\n" + SIG + "\n  letI : CommRing ℤ := Int.instCommRing\n  MPH_P^n-1",
}
HEAD = """import TASA.MetaPellHistory
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace TASA
"""
TAIL = """
-- Equality is definitional, not a weaker numerical check.
theorem MPH_H_experimental_eq (n : ℕ) : MPH_H_experimental n = MPH_H n := by rfl
#print axioms MPH_H_experimental_eq
end TASA

run_cmd do
  let env ← getEnv
  let forbidden : List Name :=
    [\x60Real, \x60Complex, \x60NNReal, \x60ENNReal, \x60EReal, \x60riemannZeta, \x60LSeries, \x60TASA.AppendixY.Spectrum]
  for root in [\x60TASA.MPH_H, \x60TASA.MPH_H_experimental] do
    let (_, state) := ((Lean.CollectAxioms.collect root).run env).run {}
    let mut count : Nat := 0
    for name in state.visited do
      if forbidden.any (fun ns => ns.isPrefixOf name) then
        count := count + 1
    logInfo m!"MPH EXPERIMENT {root}: {count} forbidden declarations"
    if root == \x60TASA.MPH_H then
      if count == 0 then
        throwError "Baseline MPH_H no longer has the expected analytic dependency"
    else
      unless count == 0 do
        throwError "Candidate still has an analytic dependency"
"""

def prepare():
    original = SRC.read_text(encoding="utf-8")
    assert original.count(OLD) == 1, "The certified MPH_H definition has changed"
    selected = None
    for label, candidate in VARIANTS.items():
        p = Path("MPH-PROBE.lean")
        p.write_text(HEAD + candidate + "\n" + TAIL, encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(p)],
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        logfile = Path(f"mph-probe-{label}.log")
        logfile.write_text(proc.stdout, encoding="utf-8")
        print(f"Candidate {label}: exit={proc.returncode}\n{proc.stdout}", flush=True)
        if proc.returncode == 0 and "sorryAx" not in proc.stdout:
            selected = (label, candidate)
            Path("MPH-PROBE-SELECTED.lean").write_text(p.read_text(encoding="utf-8"), encoding="utf-8")
            break
    if selected is None:
        raise SystemExit("No definitionally equal, clean candidate passed; no source was changed.")
    label, candidate = selected
    new = candidate.replace("MPH_H_experimental", "MPH_H")
    Path("MPH-EXPERIMENT-SELECTION.txt").write_text(label + "\n" + new + "\n", encoding="utf-8")
    SRC.write_text(original.replace(OLD, new), encoding="utf-8")
    print("Selected:", label, flush=True)

def extract_audit():
    # Reuse the exact strict audit from the base revision, including its nonzero status.
    lines = Path(".github/workflows/geneze-ii-audit.yml").read_text(encoding="utf-8").splitlines()
    at = lines.index("      - name: Strict Geneze II audit")
    start = lines.index("        run: |", at) + 1
    end = next(i for i in range(start, len(lines)) if lines[i].startswith("      - "))
    assert all(not l or l.startswith("          ") for l in lines[start:end])
    Path("MPH-REUSED-AUDIT.sh").write_text("\n".join(l[10:] for l in lines[start:end]) + "\n", encoding="utf-8")

def roots(path):
    with path.open(newline="", encoding="utf-8") as f:
        return {r["root"]: r for r in csv.DictReader(f, delimiter="\t")}

def graph_blocked(path):
    with path.open(newline="", encoding="utf-8") as f:
        return {r["source"] for r in csv.DictReader(f, delimiter="\t") if r["entry"] == "blocked"}

def compare():
    old = Path("baseline-audit")
    assert (old / "GENEZE-II-COMMIT.txt").read_text().strip() == BASE
    before = roots(old / "GENEZE-II-NATIVE-ROOTS.tsv")
    after = roots(Path("GENEZE-II-NATIVE-ROOTS.tsv"))
    assert set(before) == set(after) and len(after) == 251
    old_block = graph_blocked(old / "GENEZE-II-NATIVE-GRAPH.tsv")
    new_block = graph_blocked(Path("GENEZE-II-NATIVE-GRAPH.tsv"))
    removed = sorted(old_block - new_block)
    added = sorted(new_block - old_block)
    changed = []
    fields = ("type_targets", "proof_targets", "value_targets", "constructor_targets", "distinct_targets")
    with Path("MPH-EXPERIMENT-DELTA.tsv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(("root", "module", "source", "before_class", "after_class", *("before_" + k for k in fields), *("after_" + k for k in fields)))
        for name in sorted(before):
            a, b = before[name], after[name]
            w.writerow((name, a["module"], a["source"], a["classification"], b["classification"], *(a[k] for k in fields), *(b[k] for k in fields)))
            if any(a[k] != b[k] for k in ("classification", *fields)):
                changed.append(name)
    summary = {
        "baseline_commit": BASE,
        "baseline_run": 50134735783,
        "roots_before": dict(Counter(r["classification"] for r in before.values())),
        "roots_after": dict(Counter(r["classification"] for r in after.values())),
        "newly_clean": sorted(name for name in before if before[name]["classification"] != "clean" and after[name]["classification"] == "clean"),
        "newly_affected": sorted(name for name in before if before[name]["classification"] == "clean" and after[name]["classification"] != "clean"),
        "changed_roots": changed,
        "distinct_forbidden_before": len(old_block),
        "distinct_forbidden_after": len(new_block),
        "removed_forbidden_names": removed,
        "added_forbidden_names": added,
    }
    Path("MPH-EXPERIMENT-SUMMARY.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: (len(v) if isinstance(v, list) else v) for k,v in summary.items()}, indent=2))
    print("Newly clean roots:", *summary["newly_clean"], sep="\n")
    print("Newly affected roots:", *summary["newly_affected"], sep="\n")

if __name__ == "__main__":
    import sys
    {"prepare": prepare, "extract-audit": extract_audit, "compare": compare}[sys.argv[1]]()
