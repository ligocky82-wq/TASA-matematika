# TASA 6.3 — editorial consolidation

Author: Marek Ligocký
Editorial branch: editorial-6.3
Frozen publication baseline: [v1.3.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0), commit `f9658ceeb1e925e92a1587f6facbbe2102906b1e`.
Certified mathematical baseline: `f4413fe41b05c2202299446317e30176cfdb6009`.
Status: editorial work in progress. Existing release tags remain immutable.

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

The final 6.3 PDF set is a new editorial edition of these four manuscripts. The existing PDFs remain the baseline until individually redacted, checked against their mathematical content, and rendered for verification.

## Completion gates

- [x] Branch created from published v1.3.0.
- [x] Existing Root–Core–X–Y–Z narrative and formal anchors mapped.
- [x] First positive-language pass of README, Appendix Z text and three certificates.
- [ ] Page-by-page editorial revision and visual validation of the four PDFs.
- [ ] Final publication links and checksums for the revised PDFs.
- [ ] Confirm zero changes to Lean and dependency manifests against certified source.
- [ ] Standard and clean Lean build on the editorial branch.
- [ ] Publish only after editorial and source-integrity checks.
