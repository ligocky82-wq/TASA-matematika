# TASA extensions 6.2
Two independent libraries on the immutable TASA base ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6.
Priority A: TASAAppendixX (Appendix X, version 1.0, statements X.1-X.16).
Priority B: TASA62Extensions (mathematical additions in book 6.2 only).
The base is a pinned Git dependency. No edits to TASA.lean, TASA/, or the original Lake configuration.
Build from this directory: lake exe cache get; lake build TASAAppendixX; lake build TASA62Extensions.
Status: see certification/APPENDIX-CONCORDANCE.tsv and APPENDIX-SCOPE-AUDIT.md for current declaration-level evidence.

## Synchronized mathematics and certification
Every new or modified mathematical claim in Appendix X or book 6.2 must have a corresponding Lean declaration, its explicit hypotheses, and a concordance entry in the same change set. A submitted proof is not certified until the extensions verification workflow succeeds for that exact revision. Fix failed proofs before proceeding to another mathematical block. Preserve prior green revisions as reproducible checkpoints. The two libraries remain separate and share only the pinned original base; do not make a further appendix simply to accommodate late changes. Do not silently weaken a statement to obtain a successful build: record any difference from the source formulation, and reconcile it before releasing the text. Textual changes are not finalized until the matching mathematical certification is green.

## Appendix X certification checkpoint
The numbered theorem corpus and integrated genesis-to-analysis certificate passed at `372d5291f27cbd5cf10b40305b0663b7921282f4` (GitHub Actions 48142020884). All 165 names in the concordance were checked against actual proof dependency reports. Use this immutable revision as the certified Appendix X checkpoint; the separate book library is not yet a certified mathematical extension.

## Book 6.2 scope lock
Only exact mathematical statements in the frozen final book that are absent from the frozen Lean 1.0.0 are formalization targets. No additional mathematical generalizations. See certification/BOOK62-SCOPE-AUDIT.md for source-specific comparisons; proof helpers are distinguished from manuscript targets.
