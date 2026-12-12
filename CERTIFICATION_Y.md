# TASA Appendix Y — formal certification record

Author: Marek Ligocký
Date: 2026-12-09
Frozen baseline: ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6
Verified source commit: 1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7
Lean / Mathlib: v4.19.0

## Verification evidence

- Standard verification: SUCCESS, run [48377224577](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577), job 148565154832.
- Clean reproduction: [48377224429](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429), job 148565154542; SUCCESS. Clean build without project cache and root-file verification completed. The checksum artifact is [16322354383](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429/artifacts/16322354383). All eleven entries in SOURCE-Y-SHA256.txt match the SHA-256 lines printed by this clean workflow.
- The standard verification rejected unfinished proof placeholders and completed the full build and the root-file check.
- The log of the standard build gives exactly `[propext, Classical.choice, Quot.sound]` for each of the nine printed declarations in AppendixYFinal, including `TASA.AppendixY.Final.constructive_audit`. There is no `sorryAx` dependency in those declarations.

## Exact inventory of the new source files

| Module | theorem | def | structure | Lines |
|---|---:|---:|---:|---:|
| TASA/AppendixY.lean | 19 | 4 | 0 | 188 |
| TASA/AppendixYMain.lean | 17 | 5 | 0 | 192 |
| TASA/AppendixYConfrontation.lean | 10 | 3 | 0 | 97 |
| TASA/AppendixYBridgeX.lean | 21 | 6 | 0 | 172 |
| TASA/AppendixYCarrier.lean | 13 | 3 | 0 | 121 |
| TASA/AppendixYZoom.lean | 8 | 0 | 0 | 128 |
| TASA/AppendixYSpectrum.lean | 8 | 4 | 0 | 89 |
| TASA/AppendixYReference.lean | 16 | 2 | 0 | 182 |
| TASA/AppendixYOperations.lean | 19 | 10 | 0 | 292 |
| TASA/AppendixYFinal.lean | 29 | 5 | 1 | 302 |
| **Total** | **160** | **42** | **1** | **1763** |

Counts are source declarations beginning with theorem, def or noncomputable def, and structure, not the number of internally generated Lean constants. Instances and generated structure projections are not included. Line counts include comments and internal blank lines, excluding trailing empty lines. The previous nine-module inventory of 132 was an overcount by one; the correct number is 131.

## Main certified proposition

`TASA.AppendixY.Final.constructive_audit : TASA.AppendixY.Final.Audit`

Its fourteen fields establish exact prime classification/count, complete ordered native genesis, actual recursive history, period-dependent phase bound, boundary compensation, scalar and fixed-period observation obstructions, a zero-set decoder obstruction for filtered product images, coefficient inversion, exact count from the generated layer, actual residue transport, and equality of L-series with the finite Euler product image in Re(s)>1.

The constructive outputs are exact finite arithmetical classification and counting without RH or zeta-zero data as inputs. The zero-set witness proves non-injectivity of the zero-location observation on the family of filtered images. The formal certificate covers the stated finite constructions, multiplier identities and zero-location sets. Holomorphic continuation and zero multiplicities belong to separate analytic specifications.

## Preservation of the baseline

The GitHub comparison against the frozen baseline shows only ten new Lean modules, two new documentation files, and twenty appended lines in TASA.lean (ten imports and blank lines). No original mathematical module was changed or removed. The documentation commits after the verified source do not change these ten Lean files.

## Reproduction

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout 1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

See the GitHub workflow logs for the precise clean-reproduction procedure, SOURCE-Y-SHA256.txt and SOURCE-Y-GIT-BLOBS.txt for the exact source identities. Git blob IDs are not SHA-256 file checksums.
