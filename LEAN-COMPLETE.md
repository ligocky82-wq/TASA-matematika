# TASA — Lean Complete v1.0.0

Author of the mathematical corpus: Marek Ligocký.

**Status:** LC1–LC10 verified in all three workflows. Frozen mathematical source: [d9be16d](https://github.com/ligocky82-wq/TASA-matematika/commit/d9be16de0f7cf5ee5a1a336de063b5c92c4883e6). [Complete certificate](CERTIFICATION-LEAN-COMPLETE.md).

Frozen source snapshot: [3b59fe7b4d55718f486cc24208f08b8624afb499](https://github.com/ligocky82-wq/TASA-matematika/commit/3b59fe7b4d55718f486cc24208f08b8624afb499).
Archive branch: [pre-lean-complete-20261214](https://github.com/ligocky82-wq/TASA-matematika/tree/archive/pre-lean-complete-20261214).
All 50 historical Lean files (12,584 physical lines) are preserved byte for byte. Existing publications, release tags and certificates are not replaced.

The single root Lake project exposes TASA, TASAAppendixX, TASA62Extensions and LeanComplete. Appendix X is compiled from its existing source paths against the current local TASA, without fetching a second historical TASA package. The nested historical Lake configuration remains as an archival artifact; run the new build from the repository root.

## Reproduction

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout d9be16de0f7cf5ee5a1a336de063b5c92c4883e6
lake exe cache get
lake build TASA TASAAppendixX TASA62Extensions LeanComplete
lake env lean -DwarningAsError=true LeanComplete/Concordance.lean
lake env lean -DwarningAsError=true LeanComplete/Composition.lean
```

Lean 4.19.0 and the existing Mathlib dependency lock are retained. The certified integration adds cross-module statements for equality of Pell bits, next generators, complete layer states, genealogical addresses, and prediction under the X horizon. These LC1–LC6 statements passed the cited clean build. The Composition module adds 13 theorem declarations and a rational state embedding: LC7 count/capacity/density, LC8 paired phase residue, LC9 formal-raster and finite-prefix inverse correspondence and W16 embedding, LC10 joint certificate. All 21 cross-module declarations passed the clean joint build and explicit dependency audit. The W16 embedding establishes equality of the rational and integer Pell states and their full tick, not identity of geometric and arithmetic residual values.

The clean workflow verifies source preservation, compilation of every tracked Lean source, absence of unfinished declarations, and explicit axiom reports for the new bridges and existing X and Geneze audits. This is a scoped composition audit, not a claim that every possible mathematical correspondence has been proved.

[Verification runs](https://github.com/ligocky82-wq/TASA-matematika/actions/workflows/lean-complete.yml)

## For media and AI review

53 source files, 12,820 lines, 470,202 bytes. [AI review guide](AI-REVIEW.md) · [JSON source index](AI-SOURCE-INDEX.json) · [Certificate](CERTIFICATION-LEAN-COMPLETE.md).
