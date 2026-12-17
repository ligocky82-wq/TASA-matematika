"""Verify the exact localized Geneze II finalization patch against its frozen base."""
import csv
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess

BASE = "21752d725d497ec3ebcdffaf97b0921b652140ac"
MANIFEST = Path("scripts/geneze-ii-finalization.json")
ALLOWED = {"Int.instNormedCommRing", "Rat.instNormedField", "Int.instNormMulClass"}

PROBE = """
import TASA.MetaPellHistory
import TASA.GenesisRoot
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_cmd do
  let env ← getEnv
  let forbidden : List Name :=
    [\x60Real, \x60Complex, \x60NNReal, \x60ENNReal, \x60EReal, \x60riemannZeta, \x60LSeries, \x60TASA.AppendixY.Spectrum]
  for root in [\x60TASA.MPH_H, \x60TASA.GenesisRoot.phase_transport] do
    let (_, state) := ((Lean.CollectAxioms.collect root).run env).run {}
    let mut count : Nat := 0
    for name in state.visited do
      if forbidden.any (fun ns => ns.isPrefixOf name) then
        count := count + 1
    logInfo m!"FINALIZATION LOCAL {root}: {count} forbidden declarations"
    unless count == 0 do
      throwError m!"Local target still has an analytic dependency: {root}"
"""

def verify():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert m["base"] == BASE, "Wrong frozen base"
    assert len(m["local_scopes"]) == 67
    groups = defaultdict(list)
    for row in m["local_scopes"]:
        assert set(row["instances"]) <= ALLOWED and row["instances"]
        assert row["path"].startswith("TASA/")
        groups[row["path"]].append(row)
    replacement = m["verified_proof_replacement"]
    assert replacement["path"] == "TASA/GenesisRoot.lean"
    changed = set(subprocess.check_output(
        ["git","diff","--name-only",BASE,"HEAD"], text=True).splitlines())
    expected_paths = set(groups) | {replacement["path"]}
    assert {p for p in changed if p.endswith(".lean")} == expected_paths
    assert changed == expected_paths | {
        "scripts/geneze-ii-finalization.json",
        "scripts/check-geneze-ii-finalization.py",
        ".github/workflows/geneze-ii-finalization.yml"
    }, changed - expected_paths
    for path in sorted(expected_paths):
        original = subprocess.check_output(["git","show",f"{BASE}:{path}"]).decode("utf-8")
        if path in groups:
            lines = original.split("\n")
            for row in sorted(groups[path], key=lambda x:x["line"], reverse=True):
                i = row["line"]-1
                assert lines[i] == row["header"], (path, row)
                lines.insert(i, "attribute [-instance] " + " ".join(row["instances"]) + " in")
            expected = "\n".join(lines)
        else:
            assert original.count(replacement["before"]) == 1
            expected = original.replace(replacement["before"], replacement["after"])
        actual = Path(path).read_bytes().decode("utf-8")
        assert actual == expected, f"Unexpected mathematical source edit in {path}"
    assert len({r["decl"] for r in m["local_scopes"]}) == 67
    print("PASS: exact 67 scoped instance selections plus one verified proof-body replacement")
    print("PASS: no other source, license, representation, counterexample or toolchain change")
    Path("FINALIZATION-LOCAL-PROBE.lean").write_text(PROBE, encoding="utf-8")

def extract_audit():
    # Reuse the exact strict audit from the base revision, including its nonzero status.
    lines = Path(".github/workflows/geneze-ii-audit.yml").read_text(encoding="utf-8").splitlines()
    at = lines.index("      - name: Strict Geneze II audit")
    start = lines.index("        run: |", at) + 1
    end = next(i for i in range(start, len(lines)) if lines[i].startswith("      - "))
    assert all(not l or l.startswith("          ") for l in lines[start:end])
    Path("FINALIZATION-REUSED-AUDIT.sh").write_text("\n".join(l[10:] for l in lines[start:end]) + "\n", encoding="utf-8")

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
    with Path("FINALIZATION-EXPERIMENT-DELTA.tsv").open("w", newline="", encoding="utf-8") as f:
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
    Path("FINALIZATION-EXPERIMENT-SUMMARY.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: (len(v) if isinstance(v, list) else v) for k,v in summary.items()}, indent=2))
    print("Newly clean roots:", *summary["newly_clean"], sep="\n")
    print("Newly affected roots:", *summary["newly_affected"], sep="\n")

if __name__ == "__main__":
    import sys
    {"verify": verify, "extract-audit": extract_audit, "compare": compare}[sys.argv[1]]()
