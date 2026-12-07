# TASA extensions 6.2
Two independent libraries on the immutable TASA base ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6.
Priority A: TASAAppendixX (Appendix X, version 1.0, statements X.1-X.16).
Priority B: TASA62Extensions (mathematical additions in book 6.2 only).
The base is a pinned Git dependency. No edits to TASA.lean, TASA/, or the original Lake configuration.
Build from this directory: lake exe cache get; lake build TASAAppendixX; lake build TASA62Extensions.
Status: initial candidate; see certification/APPENDIX-CONCORDANCE.tsv. No claim of successful new compilation until CI returns success. X.1 classification submitted in full; pending CI.
