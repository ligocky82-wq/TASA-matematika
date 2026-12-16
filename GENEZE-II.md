# TASA — Geneze II (development)

Baseline: `f6b37240922ac39023dbc02f49f99e0ac753f118` (lean-complete). Historical sources are frozen.
Lean 4.19.0 / Mathlib v4.19.0, using the existing lock files and MIT license.

## First block: G.8–G.10
- G.8: complementary registers, signed reconstruction and nested cuts.
- G.9: native prefix counts, signed capacity and residue, injectivity, finite inverse.
- G.10: sum/difference operator, integral reversibility, conjugacy to the original Pell step, orientation, and exact capacity transition defect.

Source: [Algebra.lean](TASA/GenezeII/Algebra.lean).
41 proposed theorem declarations. Certification is contingent on successful strict Lean compilation and all dependency reports. No claim of verification before CI success.

## Reproduce
```sh
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA/GenezeII/Algebra.lean
```

Subsequent blocks G.11–G.26 will be added only as separate auditable modules.
