# Book 6.2: scope lock and first source comparison

Target: TASA_6.2_FINAL_LaTeX.zip, SHA256 dfe55864567b3a59fcad722c331ef0c7562d9da2bc7ca91c53c1f350cf212633.
Baseline: frozen TASA Lean 1.0.0, ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6. The final archive includes the frozen source and reproduction/lean_concordance.tsv, not a proof of every identity in the manuscript.
Scope: only mathematical statements explicitly present in the final manuscript and not already expressed by the frozen Lean declarations. No novel conjectures or stronger target statements. Helper lemmas may be used solely to prove these targets. Do not import Appendix X to substitute for comparison with the frozen baseline.

## Initial verified source matches
- parts/IVa.tex, theorem thm:W0kernel: frozen W0_dimension_gcd, W0_odd_equiv, W0_even_equiv establish the kernel; explicit rank formula absent from frozen declaration inventory, now W0_rank.
- parts/IVa.tex, W0 subsection Geometrická fáze, společná perioda a odložený návrat: explicit zero readout for 1 <= k < m and return at m, now W0_delayed_return and W0_exact_return; cycleShift_iterate is a helper, not a separate new book result.
- parts/IVa.tex, W1 theorem Předepsání hodnot a derivací: frozen jointInsert, W1_joint_insert_values, W1_joint_insert_derivatives, W1_joint_insert_degree and W1_joint_kernel provide ingredients. Explicit uniqueness and existence/uniqueness now W1_joint_unique and W1_joint_exists_unique.
- parts/IVa.tex, W1 paragraph Přesný prostor všech diferenčních pravidel: explicitly requires a linear section for each linear L. Frozen W1_arbitrary_derivative only prescribes derivative vectors. W1_rule_section is a certified helper; W1_linearSection and W1_linearSection_spec directly express the manuscript's linear section. Submitted, not certified until CI passes.
- First seven declarations certified at aee69f6884149332d834b13ca1ebd637bb756413, CI 48148694566; all have a manuscript target or direct proof-helper role.
- Remaining explicit IVa identities include W0 factor 12 to 3, common period, spectral polynomial gcd; W1 barycentric matrix and jet algebra quotient (the joint kernel itself is already frozen). These are textual identities, not proposed new research.
- The other parts are not yet exhaustively compared. For example VIII, section Společný integrální mechanismus historických registrů, contains the general monic polynomial compatibility theorem (image and kernel); review its precise scope against frozen specific K15/K18/K30 before formalization.

- CI 48154320804 passed all nine earlier book declarations. IV.1 subsection Faktor dvanácti stavů na tři explicitly gives qi=I, qS12=S3q, qu12=4u3, qa12=0. First concrete rational instance submitted; the manuscript is over fields of characteristic not two, so this instance alone does not close the general claim. Remaining general statement and reflection are still open.

- CI 48239214273: constant transfer elaborated without sorryAx; three other factor identities failed in finite index normalization. Replaced automatic rational reduction with explicit modular index equalities and field arithmetic, directly at manuscript generality (4 nonzero for the section). Await green CI; previous nine declarations remain certified. No new manuscript target added.
