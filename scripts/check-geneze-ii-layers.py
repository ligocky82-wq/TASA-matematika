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
