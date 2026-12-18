# TASA — Geneze II (development)

Frozen baseline: `f6b37240922ac39023dbc02f49f99e0ac753f118` (lean-complete). Lean 4.19.0 / Mathlib v4.19.0. Historical sources, lock files and MIT license are unchanged.

## Architecture correction
The previous version mixed the complex realization with discrete birth and transport proofs. This revision makes the native construction precede all complex root evaluation. Native arithmetic uses natural and integer values, exact rational operations, modular matrices and abstract ring identities. The latter are universal algebraic identities, not a choice of real or complex scalars.

| Layer | Module | Public dependency reports |
|---|---|---:|
| Native | [Algebra](TASA/GenezeII/Algebra.lean) | 41 |
| Native | [Phase](TASA/GenezeII/Phase.lean) | 36 |
| Native | [Spectrum](TASA/GenezeII/Spectrum.lean) | 55 |
| Native | [Polarization](TASA/GenezeII/Polarization.lean) | 24 |
| Native | [NativeInheritance](TASA/GenezeII/NativeInheritance.lean) | 10 |
| Native | [PrimePattern](TASA/GenezeII/PrimePattern.lean) | 19 |
| Native | [Unified](TASA/GenezeII/Unified.lean) | 17 |
| Native | [Limits](TASA/GenezeII/Limits.lean) | 8 |
| Native | [NativeResidual](TASA/GenezeII/NativeResidual.lean) | 4 |
| Representation | [Inheritance](TASA/GenezeII/Inheritance.lean) | 25 |
| Representation | [AnalyticConfrontation](TASA/GenezeII/AnalyticConfrontation.lean) | 15 |
| | Total | 254 |

- Polarization: zero-norm separator uses integer descent instead of irrationality of a real square root.
- NativeInheritance: phase/polarity transport is isolated before any complex generator.
- PrimePattern: first birth is established by exact cross-multiplied addresses, not complex points.
- Unified: the central theorem gives native Pell occupancy, address birth, exact modular order, cardinality, and phase transport without complex values.
- Limits: arbitrary integer/rational precision bounds replace real limit targets.
- NativeResidual: exact residue transfer and native birth recovery precede analytic comparison.
- Inheritance and AnalyticConfrontation: downstream realization, including complex root completeness, representation of the unified theorem, and historical analytic comparisons. No identification of binomial roots with zeta zeros is assumed.

Historical import caveat: frozen AppendixYReference/AppendixYBridgeX/AppendixYFinal and Mathlib are still reused. Some historical import chains contain analytic declarations. The static guard is supplemented by a new kernel-environment traversal of all native theorem and definition roots, rejecting named analytic namespace prefixes. Its first result is pending. See [historical scalar inventory](GENEZE-II-SCALAR-INVENTORY.md). The frozen branch is not rewritten.

Last recorded strict compilation before refactor: [50100429935](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/50100429935), first seven modules, 201 declarations. All revised modules require fresh verification. Remaining work includes common-factor, tensor/quotient realization, original modulo-20 interpretation and the asymptotic asymmetry formulation in discrete precision terms.

## Reproduce
```sh
lake exe cache get
lake build TASA
python3 scripts/check-geneze-ii-layers.py
mkdir -p .lake/build/lib/lean/TASA/GenezeII
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Algebra.olean TASA/GenezeII/Algebra.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Phase.olean TASA/GenezeII/Phase.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Spectrum.olean TASA/GenezeII/Spectrum.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Polarization.olean TASA/GenezeII/Polarization.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/NativeInheritance.olean TASA/GenezeII/NativeInheritance.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/PrimePattern.olean TASA/GenezeII/PrimePattern.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Unified.olean TASA/GenezeII/Unified.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Limits.olean TASA/GenezeII/Limits.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/NativeResidual.olean TASA/GenezeII/NativeResidual.lean
lake env lean -DwarningAsError=true GENEZE-II-NATIVE-DEPS.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Inheritance.olean TASA/GenezeII/Inheritance.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/AnalyticConfrontation.olean TASA/GenezeII/AnalyticConfrontation.lean
```

All 254 dependency reports are required; no unfinished proofs or project-specific axioms. No finite numerical horizon is a certification requirement.

## G.13 rational carrier completion
Explicit four-coordinate multiplication with relation z^4=1/4, mutually inverse channel maps, complementary zero factors, orthogonal projectors, associativity and unit. Eight new theorem reports submitted for verification.

## G.14 common-power reconstruction
Four additional algebraic theorems: compatible exponents, opposite-sign obstruction, Bezout reconstruction and converse. These are pointwise algebraic identities, not yet a polynomial gcd theorem. Submitted for verification.

## G.16 cyclic carrier extension
Eight theorem reports: cyclic address iteration, exact return, reduction between divisible depths, Pell return equivalence, phase readout, complementary product and rational projector identities. G.14 converse closes its remaining reflexive conjunction. General polynomial quotient and tensor construction remain separate obligations.
