# TASA — Geneze II (development)

Baseline: `f6b37240922ac39023dbc02f49f99e0ac753f118` (lean-complete). Historical sources are frozen.
Lean 4.19.0 / Mathlib v4.19.0; existing lock files and MIT license.

## G.8–G.10 — certified
[Algebra.lean](TASA/GenezeII/Algebra.lean): 41 theorem declarations; all three workflows passed at [c44d595](https://github.com/ligocky82-wq/TASA-matematika/commit/c44d595bca07f6aa6358379ba1c44bd3b818538e). [Strict dependency audit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49840849073).
Complementary registers, native signed residue, exact inverse, integral reversibility and the original Pell intertwining; capacity transition defect.

## G.11–G.12 — submitted for strict verification
[Phase.lean](TASA/GenezeII/Phase.lean): 36 new theorem declarations.
Original tick and frozen two-step orbit; four scalar ladders; mod-4 phase table; dyadic coefficient witnesses and exact modular order; four-channel integer phase readout and scaled inverse; rational phase operator, square/fourth power and energy law.
The full rational rotation residual and later spectral modules remain subsequent obligations. No identification with zeta zeros is assumed.

## Reproduce
```sh
lake exe cache get
lake build TASA
mkdir -p .lake/build/lib/lean/TASA/GenezeII
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Algebra.olean TASA/GenezeII/Algebra.lean
lake env lean -DwarningAsError=true TASA/GenezeII/Phase.lean
```

All 77 theorem dependencies must be reported; no project-specific axioms or unfinished proofs.
