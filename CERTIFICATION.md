# Verification certificate — mathematical source snapshot

Author: Marek Ligocký  
Reference: TASA 6.1  
Verified commit: `253d030c66313031f3bf8909657442b08eaa082a`  
CI: [Lean verification #92](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/47676443600), SUCCESS, 6 December 2026.  
Lean 4.19.0; Mathlib v4.19.0; warningAsError enabled.

## Source inventory

| File | Lines | UTF-8 bytes | Theorem/lemma | Definitions etc. |
|---|---:|---:|---:|---:|
| TASA/ClosureAudit.lean | 128 | 4621 | 11 | 2 |
| TASA/Core.lean | 2651 | 85913 | 279 | 102 |
| TASA/Genesis.lean | 160 | 5027 | 19 | 6 |
| TASA/GenesisClosure.lean | 132 | 4385 | 15 | 7 |
| TASA/MetaHistory.lean | 96 | 3572 | 7 | 5 |
| TASA/MetaPellHistory.lean | 297 | 10456 | 24 | 7 |
| TASA/MetaPellW11.lean | 39 | 1089 | 3 | 1 |
| TASA/MetaReturn.lean | 105 | 3918 | 9 | 0 |
| TASA/W10Rank.lean | 374 | 12286 | 11 | 6 |
| TASA/W11.lean | 151 | 5318 | 9 | 13 |
| TASA/W11Rank.lean | 134 | 4182 | 5 | 4 |
| TASA/W12.lean | 82 | 3012 | 7 | 4 |
| TASA/W13.lean | 214 | 7345 | 19 | 27 |
| TASA/W14.lean | 211 | 7770 | 14 | 9 |
| TASA/W15.lean | 120 | 4037 | 13 | 11 |
| TASA/W16.lean | 131 | 4230 | 16 | 8 |
| TASA.lean | 23 | 300 | 0 | 0 |
| Total | 5048 | 167461 | 461 | 212 |

Counts are source-level counts of explicit declarations matching theorem/lemma and def/abbrev/structure/inductive, including private and auxiliary declarations. Lines include comments and blank lines. Generated declarations, Mathlib and documentation are excluded.

## Verification scope

The full root target built successfully in CI #92. The workflow rejects source occurrences of unfinished proof markers and explicit axiom declarations, and runs Lean with warnings treated as errors. Selected printed transitive axiom dependencies contain standard Lean axioms only (propext, Classical.choice, Quot.sound as applicable); no sorryAx was reported for the audited declarations. This is not a separately executed exhaustive transitive axiom audit of all declarations.

The 17 witness blocks, transfer algebra, history, Pell closure and genesis/reconstruction modules are represented in the compiled corpus. Compilation certifies the encoded statements, not every proposition in the reference manuscript. The K1–K30 ledger in RELEASE-AUDIT.md documents unresolved correspondence and partial coverage. Counts of distinct counterexamples, independent discoveries and complete composition edges have not been independently classified and are not inferred from declaration totals.

CI #92 used the existing incremental project cache. A new clean project build is required before claiming clean-build verification. The Mathlib version tag is pinned; a committed transitive dependency manifest is still pending. No new mathematical code is introduced by this documentation package.
