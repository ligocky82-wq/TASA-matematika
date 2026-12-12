# TASA 6.3 — editorial consolidation

Author: Marek Ligocký
Editorial branch: editorial-6.3
Frozen publication baseline: [v1.3.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0), commit `f9658ceeb1e925e92a1587f6facbbe2102906b1e`.
Certified mathematical baseline: `f4413fe41b05c2202299446317e30176cfdb6009`.
Status: all three Lean checks passed on the complete editorial source revision; four revised manuscripts prepared and visually validated. The revised binary assets and audits are included in [docs/edition-6.3](docs/edition-6.3/README.md). Existing release tags remain immutable.

## Editorial architecture

**GenesisRoot → Core → Appendix X → Appendix Y → Appendix Z**

This is the order of the mathematical exposition. The formal dependencies are retained exactly as in the certified source.

| Layer | Construction and result | Existing formal anchors |
|---|---|---|
| GenesisRoot | Unit-word length and concatenation; parity; additive scalar-read obstruction; unique canonical update under the stated admissibility hypotheses; determinant phase | GenesisRoot.G_add, parity_unique, additive_read_not_injective, additive_update_unique, word_to_step, phase_transport |
| Core | Exact update and quadratic form; typed transport, composition defects, history and reconstruction | GR_core_step, GR_core_form, pell_invariant, compression_defect, Meta_fibre_obstruction, GenesisClosure, ClosureAudit |
| X | Orientation, full-tick period, common closure, native generator, modular carrier and phase residue | BridgeX.rootN_eq, X_full_order, X3_gcd, X9_next_least_missing_prime, X12_root_exact; Y carrier, zoom, reference and operations modules supply the published concordance |
| Y | Complete ordered prime generation, exact finite output, coefficient reconstruction and filtered zero-location obstruction | Final.generator_complete, native_count_exact, constructive_audit, actual_zero_decoder_obstruction |
| Z | Sharp prediction horizon, geometric transport, inverse transport and information criteria | complete_iff, geometry_zoom, inverse_prefix_exact, inverse_bit_power, pattern_capacity_difference, next_capacity_iff, next_mask_iff |

The actual Lean import of GenesisRoot is in Core. The bridge for X is located inside the Y module chain: ClosureAudit → AppendixY → AppendixYMain → AppendixYConfrontation → AppendixYBridgeX → AppendixYCarrier → AppendixYZoom → AppendixYSpectrum → AppendixYReference → AppendixYOperations → AppendixYFinal → AppendixZ. The separate historical X formal development is referenced at [its existing pinned revision](https://github.com/ligocky82-wq/TASA-matematika/tree/372d5291f27cbd5cf10b40305b0663b7921282f4/extensions/TASAAppendixX). A narrative arrow is a constructive dependency, while an import arrow is a source dependency. This editorial consolidation preserves both the existing source and the separate X development. No new import cycle or mathematics is introduced.

## Editorial rule

Every result is expressed through construction, proof, mathematical meaning, and the precise location of any structural conflict. A conflict is demonstrated by incompatible specified properties or by an explicit fibre witness. Alternative constructions are compared at the same operation and information level. Quantifiers, hypotheses, domains, exact identities, example values, and certification records are preserved.

Examples:
- Z.15: for fixed nonempty parent mask, cardinality of the forbidden phase set determines next capacity; the actual phase set determines the entire next mask. Express this information criterion directly.
- Y: exact finite classification and count are constructed without RH as an input; equal zero-location sets on the specified filtered family coexist with unequal coefficient states. Express the demonstrated failure of reconstruction directly.
- Root: express the exact admissibility class and the derived unique update as a positive theorem.
- Formal proof scope belongs to the certificate; experimental provenance belongs to the experiment section.

## Publication sources

The immutable v1.3.0 manifest identifies the following PDFs as the redaction baseline:
- TASA_6.2_FINAL.pdf, 171 pp., fb7203aff7eae95047879fda2a36f83a7292c3bd401520e935df8e38aca1d54e
- TASA_6.2_Priloha_X_FINAL.pdf, 52 pp., 4dc0f3608bdb7f80f9b3185d5a4868f81342844dd98ba1867417bf27185065bb
- TASA_6.2_Priloha_Y_FINAL.pdf, 17 pp., 02ee6db37b68492a298c24f229f81159e5e16a67dfcc845be906f2823f4e0f40
- TASA_6.2_Priloha_Z_ROZSIRENA.pdf, 12 pp., 7510496fb924ce00b2a2e0df88e8cdbb7c51f08be42b7a34d733ce80703b080a

The four revised 6.3 PDFs retain the original 252 pages, numbering and bookmarks. Forty-seven targeted content edits and version/header updates are recorded in the accompanying editorial audit. All pages were rendered; comparison outside the edited regions found no pixel differences above the audit threshold. The original source documents and release remain unchanged.

## Revised PDF manifest (prepared assets)

| File | Pages | SHA-256 |
|---|---:|---|
| TASA_6.3_FINAL.pdf | 171 | deb3b764960b365a3d6d39a067f8039154bf543913f9f4ac35eaefff46a674ee |
| TASA_6.3_Priloha_X.pdf | 52 | 70da9d5c5d1d165ff2f6cb5024809c430c33ccdeb582dc1a8ed3fadc5514f1ce |
| TASA_6.3_Priloha_Y.pdf | 17 | 3a61337a3a46317bdf3456432737ab42eaacaeb1af0928c6fe19fcda96cd9d91 |
| TASA_6.3_Priloha_Z.pdf | 12 | 626ee1ff34ffad5e26ff9607fce26fb509c4839338ffcc2c4a98a2ff27f492e1 |

## Final certified editorial revision

Immutable verified revision: [`91fd013a82e2df542c94e635debd667c945ba0e9`](https://github.com/ligocky82-wq/TASA-matematika/commit/91fd013a82e2df542c94e635debd667c945ba0e9).

| Check | Result |
|---|---|
| [Standard Lean verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48992872843) | PASS |
| [Clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48992872863) | PASS |
| [Appendix X compatibility](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48992872857) | PASS |

The X compatibility log contains 880 printed dependency reports, with no sorryAx and no dependencies outside propext, Classical.choice and Quot.sound in those reports. X_unified passed. Both package builds and the declaration-level audit passed. The root mathematical sources and configuration are identical to the certified v1.3.0 revision; the 20 restored X proof files are identical to their certified historical revision.

## Completion gates

- [x] Branch created from published v1.3.0.
- [x] Root–Core–X–Y–Z narrative and formal anchors mapped.
- [x] Four PDFs revised, all 252 pages rendered and regression-checked outside edit areas.
- [x] Prepared PDF checksums verified.
- [x] All 32 mathematical baseline files/configuration entries and all 20 restored historical X Lean files match their respective certified Git blobs.
- [x] Original mathematical core standard and clean Lean builds passed on the editorial branch ([standard](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48991508986), [clean](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48991508999)).
- [x] Appendix X historical complete build and declaration audit passed ([historical CI](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48142020884)); original proof sources restored verbatim.
- [x] Restored X compatibility build against v1.3.0 ([CI](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48991509044)).
- [x] Include prepared PDF assets, checksums and audit package in the edition directory.

The X package's direct dependency pin and build configuration are updated to the certified v1.3.0 mathematical source. Its transitive dependency revisions and proof files are unchanged. This is a package consolidation, not a change to the original TASA mathematical definitions or theorems.
