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

## G.12 continuation and G.13–G.16 — submitted for strict verification
[Spectrum.lean](TASA/GenezeII/Spectrum.lean): 35 additional theorem declarations. Exact rational rotation residual; complementary binomial factors and descendant sign laws; rational address birth iff coprime, quarter-sector parametrization and totient capacity; the frozen return modulus and full tick order. Complex root completeness, full common-factor classification, and tensor/quotient realization remain separate obligations.

## G.17–G.19 — submitted for strict verification
[Polarization.lean](TASA/GenezeII/Polarization.lean): 24 additional theorem declarations. Four pair-state ladders with coefficient 34 (distinct from the four scalar ladders with coefficient 6); polarity table, zero-norm separator, exact rational gap, strict shrinkage, quantitative upper bound and squared ratio defects. Norm separation equals 2; ratio separation is positive at each finite index but has no positive uniform lower bound by the stated upper bound. These are Pell coordinates, not a claim of a gap in the complex root circle. A direct limit formulation remains to be added.

## G.20–G.21 — submitted for strict verification
[Inheritance.lean](TASA/GenezeII/Inheritance.lean): 28 additional theorem declarations. Complex roots of the binomial carrier, unique index and exact cardinality; parity classification; cross-depth equality by exact rational address; phase multiplication table and one-way polarity transport. This closes the intended root parametrization subject to successful compilation. The full common-factor classification, tensor/quotient realization and explicit limit formulation remain separate obligations.

## G.22–G.23 — submitted for strict verification
The previous audit 49870308455 compiled the first five modules (164 public declarations) without errors or disallowed dependencies. Three proof elaboration problems in PrimePattern are repaired in the current revision.
[PrimePattern.lean](TASA/GenezeII/PrimePattern.lean): 19 additional theorem declarations. Actual first-root indices, total primitive birth capacity, maximal prime capacity, equal odd-layer phase counts, even-layer exclusion and reflection symmetry, finite cumulative asymmetry. The asymptotic ratio is a separate remaining obligation. The preceding run 49866752611 reported clean dependencies for all 164 public declarations but failed on two redundant tactics in Inheritance; these are repaired in this commit.

## G.24–G.25 — submitted for strict verification
[Unified.lean](TASA/GenezeII/Unified.lean): 18 additional public theorem declarations. Common residue carrier (20, 30, 60 and phase 4), exact projection and reconstruction of residue tuples, original native rootBit iff actual primitive complex root birth, horizon primality output iff maximal birth capacity, norm/phase transport and the joint generation theorem. Register reconstruction is of residues, not of unrestricted integer states. The original modulo-20 physical interpretation and remaining quotient/tensor and limit obligations require separate completion.

## G.26 — submitted for strict verification
[AnalyticConfrontation.lean](TASA/GenezeII/AnalyticConfrontation.lean): 19 additional public theorem declarations. Native residual recovery of actual first-root birth; exact residual transfer; explicit collisions of depth-free root, birth and polarity observations; logarithmic critical-line property of the native binomial carrier; Euler-derivative depth readout; exact historical analytic zero-decoder and spectral-limit obstructions and W15/K29. These are separate from the RH asymptotic error predicate and from identification of native and zeta zeros.

All planned numbered blocks now have a source module. Completion still requires strict compilation, the remaining detailed common-factor/tensor/quotient and limit results, verification of original modulo-20 interpretation, and the independent three-million-layer reproduction (implemented below; CI verification pending).

## Independent numerical reproduction
Run `node audits/geneze-ii-audit.js 3000000`. The reference computation inverts the divisor-sum identity using exact safe integers; an independent proper-divisor flag checks prime capacity and direct reduced-fraction enumeration verifies first-root addresses through depth 128. Aggregation of all descendants uses exact multiplier residue counts, not explicit enumeration of trillions of roots. This numerical reference is not a replacement for the native Pell generator or a Lean proof. [Expected output](audits/geneze-ii-3000000.json); [source](audits/geneze-ii-audit.js).
The numerical output was reproduced before commit; a separate workflow compares the complete JSON and records checksums.

## Reproduce
```sh
lake exe cache get
lake build TASA
mkdir -p .lake/build/lib/lean/TASA/GenezeII
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Algebra.olean TASA/GenezeII/Algebra.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Phase.olean TASA/GenezeII/Phase.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Spectrum.olean TASA/GenezeII/Spectrum.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Polarization.olean TASA/GenezeII/Polarization.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Inheritance.olean TASA/GenezeII/Inheritance.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/PrimePattern.olean TASA/GenezeII/PrimePattern.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TASA/GenezeII/Unified.olean TASA/GenezeII/Unified.lean
lake env lean -DwarningAsError=true TASA/GenezeII/AnalyticConfrontation.lean
```

All 220 theorem dependencies must be reported; no project-specific axioms or unfinished proofs.
