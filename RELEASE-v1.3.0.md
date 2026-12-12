# TASA v1.3.0 — Genesis Root and expanded Appendix Z

Author: Marek Ligocký
Status: release candidate; mathematical certification completed; PDF upload and release publication pending.
Proposed tag: v1.3.0
Target branch: genesis-root-v1.3

## Release description

This edition extends v1.2.0 without changing the historical release. It adds an independent unit-word genesis root, its verified connection to Core, and sections Z.13–Z.15 of the existing Appendix Z.

- GenesisRoot: unit-word construction, additive information-loss obstruction, classification of admissible additive updates, uniqueness of the canonical generator and determinant phase.
- Core: two connecting theorems, with the phase invariant derived from the root.
- Z.13: exact inverse hierarchical transport of counts, intervals and positive addresses.
- Z.14: equal-span and equal-cardinality geometric configurations with the same old phase but different next capacity.
- Z.15: necessary and sufficient phase data for next capacity versus full-mask reconstruction for a nonempty fixed parent.

44 new theorem declarations and 15 definitions relative to v1.2.0. Appendix Z now contains 49 theorems, 14 definitions and 646 lines. The root contains 25 theorems, 11 definitions and 292 lines. Counts include auxiliary declarations.

Lean 4.19.0 / Mathlib v4.19.0. Both standard verification and clean reproduction passed on the complete mathematical source [f4413fe41b05c2202299446317e30176cfdb6009](https://github.com/ligocky82-wq/TASA-matematika/commit/f4413fe41b05c2202299446317e30176cfdb6009). No new trusted TASA declarations; standard Lean foundations remain in use. Classification hypotheses are explicit. The scope of the certified statements is recorded in the certificates.

## Verification and documentation

- [Standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958516) — PASS
- [Clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498) — PASS
- [Source checksums](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498/artifacts/16618055582) — artifact archive digest SHA-256 50b1b966f71812ee62627b31d4761424362580a5a111686c4b7251eaaf6af69d
- [GenesisRoot certificate](CERTIFICATION_GENESIS_ROOT.md)
- [Appendix Z certificate](CERTIFICATION_Z.md)
- [Appendix Z declaration index](THEOREM-INDEX-Z.md)
- [Expanded manuscript text](docs/APPENDIX_Z.md)
- [MIT license](LICENSE)

## Prepared PDF

The locally prepared expanded Czech manuscript is named TASA_6.2_Priloha_Z_ROZSIRENA.pdf (12 A4 pages; 643868 bytes).
SHA-256:
```
7510496fb924ce00b2a2e0df88e8cdbb7c51f08be42b7a34d733ce80703b080a  TASA_6.2_Priloha_Z_ROZSIRENA.pdf
```

This checksum identifies the prepared binary, not a file already uploaded to GitHub. Preserve the existing historical PDF and upload the new file under docs/TASA_6.2_Priloha_Z_ROZSIRENA.pdf; also attach it to the new release.

## Publication checklist

- [x] Certified mathematical source
- [x] Updated theorem index and certificates
- [x] Updated expanded manuscript text and branch README
- [x] Prepared and checksummed expanded PDF
- [ ] Upload PDF to the target branch and verify checksum of the uploaded bytes
- [ ] Update manuscript manifest and README link to the uploaded PDF; remove pending-publication wording
- [ ] Verify no changes to Lean sources or dependency manifests since the certified revision
- [ ] Create new tag v1.3.0 at final publication commit on genesis-root-v1.3
- [ ] Publish GitHub release v1.3.0 with expanded PDF and release description
- [ ] Verify public release and asset link

Do not move historical tags, overwrite old releases, or substitute an unverified PDF.
