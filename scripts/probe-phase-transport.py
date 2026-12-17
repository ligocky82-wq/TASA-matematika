"""Verify Dot's direct integer proof of phase_transport in a disposable CI checkout."""
import csv
from collections import Counter
import json
from pathlib import Path

BASE = "21752d725d497ec3ebcdffaf97b0921b652140ac"
SRC = Path("TASA/GenesisRoot.lean")
OLD = """theorem phase_transport (v : ℤ × ℤ) :
    phase (step v) = -phase v := by
  have h := orientation_transport 1 2 1 1 v (step v)
  have he (w : ℤ × ℤ) : lin 1 2 1 1 w = step w := by
    apply Prod.ext <;> simp [lin,step,G_A]
  rw [he, he] at h
  change det2 (step v) (step (step v)) = -det2 v (step v)
  simpa using h"""
NEW = """theorem phase_transport (v : ℤ × ℤ) :
    phase (step v) = -phase v := by
  simp only [TASA.GenesisRoot.phase_explicit, TASA.GenesisRoot.step, TASA.GenesisRoot.G_A]
  ring"""
PROBE = """
import TASA.GenesisRoot
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
#print axioms TASA.GenesisRoot.phase_transport
run_cmd do
  let env ← getEnv
  let (_, state) := ((Lean.CollectAxioms.collect \x60TASA.GenesisRoot.phase_transport).run env).run {}
  let forbidden : List Name :=
    [\x60Real, \x60Complex, \x60NNReal, \x60ENNReal, \x60EReal, \x60riemannZeta, \x60LSeries, \x60TASA.AppendixY.Spectrum]
  let mut count : Nat := 0
  for name in state.visited do
    if forbidden.any (fun ns => ns.isPrefixOf name) then
      count := count + 1
  logInfo m!"PHASE DIRECT PROOF: {count} forbidden declarations"
  unless count == 0 do
    throwError "Updated phase_transport still depends on a forbidden namespace"
"""

def prepare():
    original = SRC.read_text(encoding="utf-8")
    assert original.count(OLD) == 1, "The original proof has changed"
    SRC.write_text(original.replace(OLD, NEW), encoding="utf-8")
    Path("PHASE-PROBE.lean").write_text(PROBE, encoding="utf-8")

def extract_audit():
    # Reuse the exact strict audit from the base revision, including its nonzero status.
    lines = Path(".github/workflows/geneze-ii-audit.yml").read_text(encoding="utf-8").splitlines()
    at = lines.index("      - name: Strict Geneze II audit")
    start = lines.index("        run: |", at) + 1
    end = next(i for i in range(start, len(lines)) if lines[i].startswith("      - "))
    assert all(not l or l.startswith("          ") for l in lines[start:end])
    Path("PHASE-REUSED-AUDIT.sh").write_text("\n".join(l[10:] for l in lines[start:end]) + "\n", encoding="utf-8")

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
    with Path("PHASE-EXPERIMENT-DELTA.tsv").open("w", newline="", encoding="utf-8") as f:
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
    Path("PHASE-EXPERIMENT-SUMMARY.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: (len(v) if isinstance(v, list) else v) for k,v in summary.items()}, indent=2))
    print("Newly clean roots:", *summary["newly_clean"], sep="\n")
    print("Newly affected roots:", *summary["newly_affected"], sep="\n")

if __name__ == "__main__":
    import sys
    {"prepare": prepare, "extract-audit": extract_audit, "compare": compare}[sys.argv[1]]()
