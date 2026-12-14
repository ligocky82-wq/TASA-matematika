# TASA — Lean Complete (integration candidate)

Author of the mathematical corpus: Marek Ligocký.

**Status:** integration and verification in progress; this branch is not yet a certified release.

Frozen source snapshot: [3b59fe7b4d55718f486cc24208f08b8624afb499](https://github.com/ligocky82-wq/TASA-matematika/commit/3b59fe7b4d55718f486cc24208f08b8624afb499).
Archive branch: [pre-lean-complete-20261214](https://github.com/ligocky82-wq/TASA-matematika/tree/archive/pre-lean-complete-20261214).
All 50 historical Lean files (12,584 physical lines) are preserved byte for byte. Existing publications, release tags and certificates are not replaced.

The single root Lake project exposes TASA, TASAAppendixX, TASA62Extensions and LeanComplete. Appendix X is compiled from its existing source paths against the current local TASA, without fetching a second historical TASA package. The nested historical Lake configuration remains as an archival artifact; run the new build from the repository root.

## Reproduction

```sh
git clone --branch lean-complete https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
lake exe cache get
lake build TASA TASAAppendixX TASA62Extensions LeanComplete
lake env lean -DwarningAsError=true LeanComplete/Concordance.lean
```

Lean 4.19.0 and the existing Mathlib dependency lock are retained. The candidate adds cross-module statements for equality of Pell bits, next generators, complete layer states, genealogical addresses, and prediction under the X horizon. These statements require a successful build before they can be described as certified.

The clean workflow verifies source preservation, compilation of every tracked Lean source, absence of unfinished declarations, and explicit axiom reports for the new bridges and existing X and Geneze audits. This is the first integration stage, not a completed audit of all possible mathematical correspondences.

[Verification runs](https://github.com/ligocky82-wq/TASA-matematika/actions/workflows/lean-complete.yml)
