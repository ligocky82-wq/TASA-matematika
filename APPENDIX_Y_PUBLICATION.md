# TASA 6.2 — Appendix Y: formal publication record

**Author:** Marek Ligocký  
**Date:** 2026-12-09  
**Status:** Public technical record; not a peer-reviewed publication.

## Verified statement

The new principal declaration is [`TASA.AppendixY.Y_main_all`](https://github.com/ligocky82-wq/TASA-matematika/blob/e734916392c3a12581d2d77589895f14f2e6c5f4/TASA/AppendixYMain.lean). It proves, for every natural horizon X, that the Pell closing-module algorithm reconstructs the prime indicator of each address a ≤ X and its exact finite count. It also proves, for every positive modulus m and every natural x, the unconditional bound

```text
b_m(a) = 1 if gcd(N_a, N_m) = 2, else 0
S_m(x) = sum of b_m(a) over 1 ≤ a ≤ x
C_m = S_m(m)
R_m(x) = m S_m(x) - C_m x
|R_m(x)| ≤ C_m (m - C_m).
```

The proof derives the prime test from the frozen Pell exact-order and strong-divisibility results. The formal horizon algorithm uses the common index h!, where h = Nat.sqrt X, with a separate Pell test for addresses ≤ h. The factorial is an integer construction with the same small prime divisors as the primorial; efficiency is not claimed. Periodicity is established for the actual prefix-count function, so the bound is not restricted to the first period.

## Evidence

- Frozen baseline: `ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6`.
- Verified code commit: `e734916392c3a12581d2d77589895f14f2e6c5f4`.
- [AppendixY.lean — 19 theorems, 4 definitions](https://github.com/ligocky82-wq/TASA-matematika/blob/e734916392c3a12581d2d77589895f14f2e6c5f4/TASA/AppendixY.lean).
- [AppendixYMain.lean — 17 theorems, 5 definitions](https://github.com/ligocky82-wq/TASA-matematika/blob/e734916392c3a12581d2d77589895f14f2e6c5f4/TASA/AppendixYMain.lean).
- [Successful main verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48314707732).
- [Clean reproduction for this exact commit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48314707816) (check the run conclusion directly).
- Previous module: [successful verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48295763163) and [successful clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48295763168).

The build log reports `Y_main_all` with dependencies `[propext, Classical.choice, Quot.sound]` only. The repository check for unfinished proofs passed.

## Reproduction

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout e734916392c3a12581d2d77589895f14f2e6c5f4
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

Pinned Lean and Mathlib: v4.19.0.

## Scope of the result

No RH assumption or zeta-zero data are inputs to the certified prime reconstruction or phase-residue bound. The latter is a bound relative to a finite periodic register's own density, not the RH-equivalent asymptotic error bound relative to the logarithmic integral. No proof or refutation of RH, independent peer review, or world-priority claim is made. The text of Appendix Y also develops correlation, energy and weighted-sum identities; the formal components of these are in the first module, not all of them in the principal declaration.

The 6.2 book, Appendix X and the frozen original source modules have not been revised. All additions are isolated on the Appendix Y branch.

## Public context

The [Clay Mathematics Institute update of 4 December 2026](https://www.claymath.org/news/millennium-prize-problems-update/) describes the formally verified RH proof announcement of 20 November 2026. TASA's constructive question is distinct from that proof.
