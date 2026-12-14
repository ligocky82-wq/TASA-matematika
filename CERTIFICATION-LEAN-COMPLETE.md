# Certificate — TASA Lean Complete v1.0.0

Author: Marek Ligocký. Verification date: 2026-12-14. License: MIT.

**Certified mathematical source:** [d9be16de0f7cf5ee5a1a336de063b5c92c4883e6](https://github.com/ligocky82-wq/TASA-matematika/commit/d9be16de0f7cf5ee5a1a336de063b5c92c4883e6).
Original frozen corpus: [3b59fe7b4d55718f486cc24208f08b8624afb499](https://github.com/ligocky82-wq/TASA-matematika/commit/3b59fe7b4d55718f486cc24208f08b8624afb499).

## Verified scope

53 Lean files, 12,820 newline-terminated physical source lines, 470,202 source bytes. All 50 historical Lean files (12,584 lines) are byte-for-byte unchanged. Three new files add 236 physical lines, including 21 cross-module theorem declarations. Lean 4.19.0 / Mathlib v4.19.0; dependency revisions locked.

| Verification | Result |
|---|---|
| [Standard build](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49338755710) | success |
| [Clean root reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49338755766) | success |
| [Complete clean build and audit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49338755709) | success |

The unified clean job verified that each tracked Lean file produced a compiled module, without a second historical TASA package. Source preservation, lockfile preservation, source checks for unfinished declarations and all audit steps succeeded. The job generated the source checksum and inventory files and uploaded the [audit artifact](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49338755709/artifacts/16785735042).

| Explicit axiom-dependency reports | Count |
|---|---:|
| LC1–LC6 | 8 |
| LC7–LC10 | 13 |
| Appendix X audit | 165 |
| Geneze audit | 17 |
| Total | 203 |

The union of reported axiom dependencies is exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx` or project-specific axioms were reported; the source scan found no prohibited incomplete declarations. These are explicit dependency reports for selected declarations, not the number of all theorems in the corpus. TASA adds no project-specific mathematical axioms; Lean/Mathlib logical foundations remain in use.

## Composition scope

LC1–LC6 prove equality of Pell readouts, independently defined generators and layer states of X and Y, their addresses and prediction correspondence below the X horizon. LC7–LC10 prove compatibility of counts, capacities, density, phase residuals, finite-prefix and formal-raster inversion, and the W16 full-tick embedding. The joint theorem `TASA.LeanComplete.complete_composition` has the precise scope and hypotheses of its statement. It is not a proof of historical priority, a peer review, or a claim that all possible interrelationships hold.

[AI review guide](AI-REVIEW.md) · [machine-readable source index](AI-SOURCE-INDEX.json).

The certified source commit is immutable. Publication-only changes do not alter its mathematical files or root build configuration.
