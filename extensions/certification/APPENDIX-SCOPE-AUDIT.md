# Appendix X — scope audit against the final LaTeX source

Certified reference: 372d5291f27cbd5cf10b40305b0663b7921282f4, CI 48142020884 (all seventeen mathematical modules and concordance audit passed).
The table APPENDIX-CONCORDANCE.tsv records declaration-level status; compilation alone is not a claim of literal coverage of every textual identity.

Source: TASA_6.2_Priloha_X_FINAL_LaTeX.zip, chapters/X02.tex–X12.tex (final 2026-12-07).
Named theorem audit:
- X.1–X.3: principal statements directly represented.
- X.4: cyclic isomorphisms, full tick shift and even-power identity; explicit embedding homomorphism and injectivity passed at 2806cbb.
- X.5: actual reduction, naturality, composition, fiber cardinality verified.
- X.6: compatible-pair multiplicative isomorphisms verified; explicit coprime direct-product specialization passed at 2d2a661.
- X.7: primitive-address equivalence, fiber cardinality, unique nonprimitive lift and retained-count law verified. Explicit order M of the removed lift, vacant-count recurrence and determinant transfer passed at 2d2a661.
- X.8: subgroup criterion verified; equivalent all-nonidentity-maximal-order formulation passed at 2d2a661.
- X.9: next prime, increasing enumeration and least-factor memory verified. Pointwise history partition passed at 2806cbb; modular-search identity and reduced-entry admission passed at 5f88bd2 (CI 48107845701).
- X.10: count, periodic residual and inverse/density verified; ResidualClosure fully compiled at f7b2483.
- X.11: count/residual recurrence and finite count history verified; local interval and rational phase-error recurrence passed at 0da0636.
- X.12: primorial construction and standard prime-count bridge verified; LCM horizon, generated horizon and both aggregate cases fully compiled at fee764c (CI 48117778689).
- X.13: raster and weighted rational evaluation, weighted formal numerator and analytic germ recovery, exact period classification, shift and block roundtrips all compiled at c457f79 (CI 48137379850).
- X.14: formal and analytic split, finite and limiting inverse verified. Finite formal and analytic history, first exponent, coefficient stabilization and formal count/residual generating identities passed at 0da0636. Uniform geometric bound and analytic history limit passed at f7b2483. Polynomial zoom fully compiled at b20b7fe; CI 48069060634. Exact prime prefix polynomial fully verified at b49cc1f (CI 48125429743).
- X.15: finite-period and matrix collision verified.
- X.16: existential weighted collision verified. The text requires a prescribed period m >= number of samples + 1 and weighted analytic injectivity; both stronger statements verified at 6bfd38e.
- X: seven-layer conjunction verified at 3de4bf6. Source X11 explicitly requires the unique generator and frozen word/orbit/phase inputs; these have now been added directly to GenesisLaw and PhaseLaw. Certified at 372d529 (CI 48142020884).
- X.10 section on Dirichlet series: Generated Dirichlet zoom, finite product, nonzero factors, extension agreement and zero equivalence certified at 7d6acaf. Arbitrary positive modulus, prime-support invariance, extension agreement and zero equivalence passed at 1915caa (CI 48100569315). Both holomorphic declarations fully certified at 7c02022 (CI 48103047280). No RH claim follows from the present certification.

Do not change the frozen PDF, LaTeX archive or main branch. Close the mathematical gaps before marking the appendix text fully formalized.

WordClosure follow-up: CI 48129031312 verified shift identity, shift read, degree bound and prime prefix without sorryAx; the two remaining proof sites are repaired using explicit zero/one readouts and a spaced natural-number inequality. No mathematical statement changed. Await green CI before integrated theorem.

CI 48131551610: exact period classification and minimum period now verified without sorryAx; remaining roundtrip syntax fixed by a named natural inequality. Await green CI.

## Final concordance audit, pass 1
Compared against final LaTeX chapters X02–X12, especially the numbered theorem inventory in X12 and the explicit root hypotheses in X11. The previous conjunction omitted explicit generator uniqueness and root orbit linkage; repaired without altering the frozen base or weakening the laws. A declaration-level audit module checks every name in the concordance and prints its transitive dependencies. Final status remains pending successful audit CI and any remaining equation-level reconciliation.

## Numbered theorem and dependency closure
Final source X11 and X12 inspected directly. All sixteen numbered theorem groups X.1–X.16 and the composite X have matching declarations in the concordance. The original book and appendix remain immutable; their historical statements about planned Lean work are superseded by this external certification record, not silently edited. CI 48142020884 succeeded, and all 165 distinct concordance names were individually matched against actual axiom-audit output: zero missing names, zero sorryAx, zero dependencies outside propext, Classical.choice and Quot.sound. The 792 log entries include repeated reports, not 792 distinct theorems. The clean reproduction of the frozen base was still running when inspected; previous clean runs passed. This closes the numbered theorem formalization milestone, not a claim that every explanatory sentence or numerical performance statement is a theorem. Remaining literal equation-level checks, if any, must be recorded before claiming exhaustive textual equivalence.
