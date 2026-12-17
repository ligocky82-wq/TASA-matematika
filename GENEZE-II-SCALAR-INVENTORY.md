# Historical scalar inventory

Frozen commit: `f6b37240922ac39023dbc02f49f99e0ac753f118`.
All 53 Lean sources in its tree were retrieved and scanned for explicit real/complex or analytic markers (including `ℝ`, `ℂ`, `Real.`, `Complex.`, `riemannZeta`, `LSeries`, `irrational`, `Tendsto`, `𝓝`, `stripZeros`). Counts are matching source lines, not counts of independent results; comments may match. 40 files had no matches; 13 had matches.

| Source | Matching lines |
|---|---:|
| TASA/AppendixY.lean | 14 |
| TASA/AppendixYCarrier.lean | 1 |
| TASA/AppendixYFinal.lean | 7 |
| TASA/AppendixYOperations.lean | 50 |
| TASA/AppendixYSpectrum.lean | 23 |
| TASA/GenezeDual.lean | 31 |
| extensions/TASAAppendixX/AnalyticHistory.lean | 2 |
| extensions/TASAAppendixX/AnalyticLimit.lean | 8 |
| extensions/TASAAppendixX/AnalyticTransfer.lean | 38 |
| extensions/TASAAppendixX/DirichletTransfer.lean | 80 |
| extensions/TASAAppendixX/MainTheorem.lean | 1 |
| extensions/TASAAppendixX/PeriodicTransfer.lean | 42 |
| extensions/TASAAppendixX/Unified.lean | 11 |

This inventory does not by itself establish the transitive dependency status of a proof. The new Geneze II audit builds its native modules first, collects declaration and definition roots, then walks the actual Lean kernel environment using Lean's CollectAxioms traversal (including declaration types and bodies). It rejects the listed analytic namespace prefixes. This is a conservative namespace policy, not a proof of independence from every possible abstract analytic construction. The frozen history is retained unchanged. If a historical mixed module contributes a prohibited dependency to a native root, the audit must report and resolve it; import availability alone does not determine proof use.
