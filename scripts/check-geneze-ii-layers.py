"""Static architecture guard; not a transitive proof dependency certificate."""
from pathlib import Path
import re
root = Path("TASA/GenezeII")
native = ["Algebra","Phase","Spectrum","Polarization","NativeInheritance","PrimePattern","Unified","Limits","NativeResidual"]
downstream = {"Inheritance", "AnalyticConfrontation"}
banned = re.compile(r"ℝ|ℂ|\bReal\.|\bComplex\.|\briemannZeta\b|\bLSeries\b|\birrational\w*|\bTendsto\b|𝓝|\bstripZeros\b")
assert {p.stem for p in root.glob("*.lean")} == set(native) | downstream
for module in native:
    source = (root / (module + ".lean")).read_text()
    for i, line in enumerate(source.splitlines(), 1):
        assert not banned.search(line), (module, i, line)
        if line.startswith("import TASA.GenezeII."):
            assert line.split(".")[-1] in native, (module, i, line)
        if line.startswith("import TASA."):
            assert line.strip() != "import TASA.GenezeDual", (module, i, line)
print("PASS: native sources have no explicit real/complex analytic tokens or downstream imports")

# Generate the roots for the kernel-environment dependency walk from the
# native declarations and definitions, rather than a manually chosen subset.
roots = set()
for module in native:
    source = (root / (module + ".lean")).read_text()
    namespace = re.search(r"^namespace ([\w.]+)$", source, re.M).group(1)
    roots.update(re.findall(r"^#print axioms ([\w.]+)$", source, re.M))
    for name in re.findall(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive) ([\w]+)", source, re.M):
        roots.add(namespace + "." + name)
assert len(roots) >= 194
header = """import TASA.GenezeII.NativeResidual
import TASA.GenezeII.Limits
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000

run_cmd do
  let env ← getEnv
  let roots : List Name := [
"""
tail = """  ]
  for name in roots do
    unless (env.find? name).isSome do
      throwError m!"Missing native audit root: {name}"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let forbidden : List Name :=
    [`Real, `Complex, `NNReal, `ENNReal, `EReal, `riemannZeta, `LSeries,
     `TASA.AppendixY.Spectrum]
  let mut blocked : Array Name := #[]
  let mut count : Nat := 0
  for name in state.visited do
    count := count + 1
    if forbidden.any (fun prefix => prefix.isPrefixOf name) then
      blocked := blocked.push name
  logInfo m!"Native dependency roots: {roots.length}; visited declarations: {count}"
  unless blocked.isEmpty do
    throwError m!"Analytic dependencies found in native closure: {blocked}"
  logInfo "PASS: native declaration closure contains no forbidden analytic namespace"
"""
Path("GENEZE-II-NATIVE-DEPS.lean").write_text(
    header + ",\n".join("    `" + name for name in sorted(roots)) + "\n" + tail
)
print(f"Generated kernel dependency check with {len(roots)} roots")
