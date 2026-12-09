# TASA — publication package, proposed v1.1.0

Author: Marek Ligocký
Software license: MIT (LICENSE).
Status: formal verification complete; publication assembly pending binary PDF upload and creation of a new GitHub release. The v1.0.0 release remains unchanged.

## Certified source

- Original release: [v1.0.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.0.0).
- Extended mathematical source: [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7).
- Combined inventory: 621 theorem/lemma declarations, 255 definitions/constructions, 27 Lean source files, 6831 source lines including root imports.
- [Standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577): success.
- [Clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429): success.

## Package inventory

| File | Status |
|---|---|
| TASA.lean, TASA/*.lean | Certified |
| lean-toolchain, lakefile.toml, lake-manifest.json | Pinned |
| LICENSE, CITATION.cff, CHANGELOG.md, README.md | Present |
| THEOREM-INDEX.md, THEOREM-INDEX-Y.md | Present |
| CERTIFICATION.md, CERTIFICATION_Y.md | Present |
| SOURCE-SHA256.txt | Original v1.0.0 manifest |
| SOURCE-Y-SHA256.txt, SOURCE-Y-GIT-BLOBS.txt | Extended source identifiers |
| APPENDIX_X_Y_CONCORDANCE.md, APPENDIX_Y_PUBLICATION.md | Present |
| docs/TASA_6.2_FINAL.pdf | Binary upload pending |
| docs/TASA_6.2_Priloha_X_FINAL.pdf | Binary upload pending |
| docs/TASA_6.2_Priloha_Y_FINAL.pdf | Binary upload pending |

The selected PDFs total 240 pages. The [PDF manifest](docs/README.md) records filenames and expected digests. Verify actual bytes against it before publication. No separate manuscript-license grant is asserted.

## Release procedure

1. Upload the three unchanged PDFs to the docs directory on the Appendix Y branch. Verify SHA-256 against the PDF manifest.
2. Update the manifest status and confirm the mathematical source has not changed since the certified commit.
3. Confirm the standard build and clean reproduction for the final release candidate (or record exact source equivalence to the already certified build).
4. Create tag v1.1.0 at the final package commit, not at the earlier source-only snapshot; preserve v1.0.0. Publish the release with the three PDF assets, CERTIFICATION_Y.md and SOURCE-Y-SHA256.txt.
5. Link the release from the default README. Protect the release/tag against accidental mutation where repository settings permit.

## Proposed release notes

**TASA — Formal Mathematical Corpus and Appendix Y v1.1.0**

This extension adds ten Lean modules and 160 theorem declarations to the existing 461-declaration mathematical corpus. It provides complete ordered prime generation via Pell closing modules, exact finite-horizon counting and residue transport, faithful formal-series and Dirichlet-series representations, and a certified obstruction to reconstruction from strip-zero locations alone for the family of filtered images. The main theorem `TASA.AppendixY.Final.constructive_audit` combines fourteen properties. It establishes constructive sufficiency for the stated tasks without RH assumptions or zeta-zero inputs, not a proof or disproof of RH. Both standard and clean verification succeeded at the source commit above.

## Remaining publication work

The current GitHub connector can write repository text files, but no direct binary file transfer or release-creation action is available in this session. The package is a documented release candidate, not an existing v1.1.0 release.
