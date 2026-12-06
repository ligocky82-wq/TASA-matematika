# TASA Lean — release closure scope

Author: Marek Ligocký
Reference: TASA 6.1 (6 December 2026).
Status: working audit, not a release certificate.

Freeze expansion: only complete existing I.1–I.6, W0–W16,
K1–K30, and the agreed meta layer. Do not edit the book until the code is frozen.

## Verified baseline
CI 84: W0–W16, MetaReturn, MetaHistory, MetaPellHistory.
Genesis repair CI 87 pending at audit start.

## Composition coverage ledger
A listed anchor is evidence of partial coverage, not certification of the whole edge.
Each edge requires matching its exact statement in the reference book.
| Edge | Reference | Current anchors / outstanding scope |
|---|---|---|
| K1 | 27.5 | W3 histories, W4 nilpotence, W5 commutator, W10 ad, W11 tensor; exact bridge audit |
| K2 | 27.2–4 | W1 joint kernel, W10 dual, W14 pair algebra, W15 truncation; full quotient isomorphisms |
| K3 | 27.6 | W6 incidence, W5 commutator, W12 spectra; explicit bridge |
| K4 | 27.7 | delta_product, W7 residual, W13 flux |
| K5 | 27.8 | W11 polarity, Meta_W13_W14_moment; involution transport |
| K6 | 27.9 | W3 720, W9 energies, W13 moments; common Gram identification |
| K7 | 28.3,28.5 | W1 kernel, W2 band, W8 rounding, W15 truncation; typed comparison |
| K8 | 28.4 | Meta_history_step; arbitrary latent horizon |
| K9 | 23.5–6 | W15 derivation and point obstruction; weighted domain |
| K10 | 22.12,23.16 | W14 brackets, W15 inverse; G5 statement |
| K11 | 27.11 | W0 shift, W15 geometric residual; exact factor map |
| K12 | 23.7 | W15_prime_power_local; full convolution |
| K13 | 27.12–28 | K20 phase, W11; modulo 30 correspondence |
| K14 | 27.12–28 | W1/W3 fibre; gcd obstruction |
| K15 | 27.21 | W15 factor certificate; fibre product mod 2 |
| K16 | 27.12–28 | W15 derivation; index arithmetic isomorphism |
| K17 | 27.12–28 | prime coding and diagonal relations |
| K18 | 27.12–28 | sparse rational address register |
| K19 | 3.15 | K19, K19_drift_step, K19_drift_recurrence |
| K20 | 27.29 | K20_minimality, K20_quotientIso |
| K21 | 24.6–8 | K21_lost_linear, K21_comp_linear, K21_comp_quadratic |
| K22 | 24.10–11 | newton_intertwines, starNewton_leibniz, K22_no_algebra_intertwiner |
| K23 | 24.5 | K23_no_common_point |
| K24 | 24.12–14 | K24_pell_defect, K24_no_integer_midpoint, K24_ratio_collision |
| K25 | 3.16,18.18,24.17 | polynomial intertwining obstruction |
| K26 | 19.16,27.30–31 | general Frobenius modular orientation |
| K27 | 17.14,28.9 | mixed Gram minor identity |
| K28 | 28.10–11 | Schur determinant ratio |
| K29 | 22.14,23.29,27.32 | W15_no_total_readout; unit nonvanishing |
| K30 | 4.14,23.27–28 | joint polynomial kernel and derivative obstruction |

## Release gates
- Verify Genesis and reconstruction.
- Map every W/K claim to exact Lean declaration(s), record missing scope.
- Audit witness dependencies using Lean declaration bodies, not filenames alone.
- Prove explicit final meta theorem without assuming its conclusion.
- Classify distinct mathematical statements; no duplicate counting as novelty.
- Clean build, audit transitive axioms of every exported theorem.
- Record exact source inventory, toolchain, commit and checksums.
- Freeze a specific code revision before starting TASA 6.2.

## Closure decision (2026-12-06)

The author elected to freeze the existing formal corpus without adding further formalizations of every manuscript edge. Outstanding correspondence items above describe scope limitations, not a failed build or mandatory additions to v1.0.0. See CERTIFICATION.md for the completed clean reproduction and source integrity record.
