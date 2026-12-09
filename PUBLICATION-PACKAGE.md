# TASA — publication package, v1.1.0

Author: Marek Ligocký
Software license: MIT (LICENSE).
Status: certified source and all three checksum-verified PDFs assembled for the [v1.1.0 release and downloads](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0). The v1.0.0 release remains unchanged.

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
| docs/TASA_6.2_FINAL.pdf | Uploaded; SHA-256 verified |
| docs/TASA_6.2_Priloha_X_FINAL.pdf | Uploaded; SHA-256 verified |
| docs/TASA_6.2_Priloha_Y_FINAL.pdf | Uploaded; SHA-256 verified |

The selected PDFs total 240 pages. The [PDF manifest](docs/README.md) records filenames and expected digests. All three uploaded files match the manifest. No separate manuscript-license grant is asserted.

## Freeze and verification

The v1.1.0 tag points to the publication commit. All Lean files, the license, the workflows and the pinned dependencies are byte-identical to the certified source commit `1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7`. `SOURCE-v1.1.0-SHA256.txt` covers the 27 Lean files and three pinned configuration files. `docs/PDF-SHA256.txt` covers the three unchanged PDFs.

Appendix X is supplied as a manuscript. The Lean source in this release is the frozen corpus plus the ten Appendix Y modules; the separate Appendix X Lean development is not included in this tag.

## Release notes

**TASA — Formal Mathematical Corpus and Appendix Y v1.1.0**

This extension adds ten Lean modules and 160 theorem declarations to the existing 461-declaration mathematical corpus. It provides complete ordered prime generation via Pell closing modules, exact finite-horizon counting and residue transport, faithful formal-series and Dirichlet-series representations, and a certified obstruction to reconstruction from strip-zero locations alone for the family of filtered images. The main theorem `TASA.AppendixY.Final.constructive_audit` combines fourteen properties. It establishes constructive sufficiency for the stated tasks without RH assumptions or zeta-zero inputs, not a proof or disproof of RH. Both standard and clean verification succeeded at the source commit above.

**Author:** Marek Ligocký. **Toolchain:** Lean 4.19.0 / Mathlib v4.19.0. **Software license:** MIT.

Appendix X is supplied as a manuscript. The Lean source in this release is the frozen corpus plus the ten Appendix Y modules; the separate Appendix X Lean development is not included in this tag.

- [Exact certified mathematical commit](https://github.com/ligocky82-wq/TASA-matematika/commit/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7)
- [Standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429)
- [PDF manifest](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/README.md)
