# TASA — Typed Audit of Mixed Mathematical Apparatus

### Generative Phase, Structural Differentiation and Mathematical Reconstruction

**Author:** Marek Ligocký  
**Reference manuscripts:** TASA 6.2 and Appendices X–Y (December 2026)  
**Latest certified release:** [v1.1.0 — Formal Mathematical Corpus and Appendix Y](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0)  
**Default-branch baseline:** v1.0.0 (unchanged mathematical source)

## Research overview

TASA develops a unified generative and reconstruction framework connecting arithmetic, geometry, algebra, discrete calculus, prime-number distribution and information preservation.

Starting from unit differentiation and a specified integer renewal rule, the framework derives geometric orientation, arithmetic phase, discrete generative ticks and exact periodic structures.

A central research contribution is the constructive function of mathematical differences, asymmetries and residues. TASA establishes concrete mathematical identities in which these quantities encode orientation, preserve generative history, enable reconstruction and participate in hierarchical structural differentiation.

The research connects selected mathematical constructions historically associated with Euclid, Theon, Pell, Newton, Euler, Liouville, Dedekind and Riemann through explicit algebraic identities, reconstruction maps and operational audits.

## Principal results

- Derivation of arithmetic phase and discrete generative ticks within the specified update class.
- Geometric interpretation of integer incommensurability and determinant orientation.
- Exact construction of arbitrary finite periods through Pell closing modules.
- Complete and ordered generation of prime numbers through periodic closure, without a predefined prime list.
- Hierarchical differentiation of the arithmetic carrier through modular refinement.
- Exact laws governing capacity, phase residues and their transport.
- Reconstruction of discrete occupancy from residue histories.
- Identification of hidden structural contributions under mathematical projection.
- Explicit counterexamples to operational preservation under selected mathematical representations.
- Constructive redundancy of the Riemann hypothesis as an input for exact prime generation, classification and counting.

The unified theorem [TASA.AppendixY.Final.constructive_audit](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) certifies fourteen properties. Its constructive sufficiency result is distinct from deciding the classical asymptotic statement of RH.

## Research architecture and publications

| Publication | Principal contribution | Documentation | PDF |
|---|---|---|---|
| TASA 6.2 | Generative algebra, reconstruction and transfer-defect laws | [Overview](docs/README-TASA-6.2.md) | [Read](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/TASA_6.2_FINAL.pdf) · [Download](https://github.com/ligocky82-wq/TASA-matematika/raw/refs/tags/v1.1.0/docs/TASA_6.2_FINAL.pdf) (171 pages) |
| Appendix X | Arithmetic phase, generative time and prime-number genesis | [Overview](docs/README-Appendix-X.md) | [Read](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/TASA_6.2_Priloha_X_FINAL.pdf) · [Download](https://github.com/ligocky82-wq/TASA-matematika/raw/refs/tags/v1.1.0/docs/TASA_6.2_Priloha_X_FINAL.pdf) (52 pages) |
| Appendix Y | Constructive arithmetic and the audit of analytical necessity | [Overview](docs/README-Appendix-Y.md) | [Read](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/TASA_6.2_Priloha_Y_FINAL.pdf) · [Download](https://github.com/ligocky82-wq/TASA-matematika/raw/refs/tags/v1.1.0/docs/TASA_6.2_Priloha_Y_FINAL.pdf) (17 pages) |

All three final manuscripts (240 pages) are included in the public v1.1.0 release. See the [publication manifest and PDF checksums](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/README.md).

## Research significance

TASA establishes a common mathematical framework for investigating how structures emerge, differentiate, preserve information and change under representation.

Its broader interpretation is that mathematical difference can be a constructive component of structural development rather than merely a measure of discrepancy. This interpretation is grounded in the specific proved identities; it is not a claim of a universal equivalence of all historical notions of error.

**Difference, orientation, phase, generative ticks and reconstruction are studied as interconnected mathematical mechanisms.**

## Formal verification — current extended corpus (Appendix Y)

The default branch preserves the original 461-declaration mathematical source. The [public Appendix Y branch](https://github.com/ligocky82-wq/TASA-matematika/tree/appendix-y-rh-audit-20261209) contains the complete extended corpus.

| Metric | v1.0.0 | Added by Appendix Y | Combined |
|---|---:|---:|---:|
| Theorem/lemma declarations | 461 | 160 | **621** |
| Definitions and constructions | 212 | 43 | **255** |
| Lean files (including root) | 17 | 10 | **27** |
| Source lines | 5048 | 1783 including root import lines | **6831** |

Both the [standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429) passed for the exact extended source commit [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7). See the [extended README](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/README.md), [certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/CERTIFICATION_Y.md), [declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/THEOREM-INDEX-Y.md), and [publication package](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/PUBLICATION-PACKAGE.md). Download the complete, immutable [v1.1.0 release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0) or open the [three PDFs and checksum manifest](https://github.com/ligocky82-wq/TASA-matematika/tree/v1.1.0/docs). The original [v1.0.0 release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.0.0) remains unchanged.

The extended corpus uses Lean 4.19.0 and Mathlib v4.19.0. It covers all 17 original witness blocks, with full or partial formal counterparts of the 30 manuscript compositions, and fourteen unified properties in Appendix Y. The separate Appendix X Lean development is not included in v1.1.0; see the [X–Y concordance](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/APPENDIX_X_Y_CONCORDANCE.md) for precise formal coverage.

## Mathematical core

- Unit words and the update of increment and total yield the integer step `T(x,y) = (x+2y,x+y)` under the specified renewal rule.
- The quadratic form `Q(x,y) = x² − 2y²` changes sign under T; the full tick P = T² preserves Q.
- For Pⁿe = (xₙ,yₙ), e = (1,0), the closing module is Nₙ = gcd(xₙ−1,yₙ). Its exact return order is n for n ≥ 1.
- The normalized closing vectors yield integral reconstruction bases and a composition law for changes of basis.
- For linear insertion i and readout p with pi = I, the compressed composition defect is pA(I−ip)Bi. The history module records the propagation of hidden contributions.
- The witness registry W0–W16 includes finite cycles, interpolation, projected products, history, holonomy, commutators, incidence, discrete differentiation, local rounding, Gram energy, derivations, tensor transport, spectra, finite fields of states, rational brackets, Euler readouts and discrete calculus.

## Verified source snapshot

| Metric | Value |
|---|---:|
| Theorem/lemma declarations | 461 |
| Definition/abbreviation/structure/inductive declarations | 212 |
| Lean source files | 17 |
| Source lines (including comments and blanks) | 5048 |
| UTF-8 bytes | 167461 |
| Lean | 4.19.0 |
| Mathlib | v4.19.0 |

Verified mathematical commit: [253d030c66313031f3bf8909657442b08eaa082a](https://github.com/ligocky82-wq/TASA-matematika/tree/253d030c66313031f3bf8909657442b08eaa082a).  
[GitHub Actions verification #92](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/47676443600) completed successfully on 6 December 2026.

The counts refer to source declarations, including auxiliary lemmas and computational certificates. They are not counts of independent novel theorems. All 17 witness blocks are represented. The K1–K30 manuscript register has partial and full formal counterparts; this release does not claim that every manuscript statement or every composition is independently formalized. See [RELEASE-AUDIT.md](RELEASE-AUDIT.md) and [CERTIFICATION.md](CERTIFICATION.md).

## Reproduce

For the complete extended corpus, install Lean via [elan](https://github.com/leanprover/elan), then use the immutable release:

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout v1.1.0
# Do not run lake update: the dependency manifest is pinned.
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
sha256sum -c SOURCE-v1.1.0-SHA256.txt
```

For a clean reproduction remove `.lake/build` before building. See the [extended certification](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/CERTIFICATION_Y.md) for the exact protocol.

### Original frozen corpus

Install Lean via [elan](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout main
# For immutable reproduction use git checkout v1.0.0
# Do not run lake update: the dependency manifest is pinned.
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

For the original baseline, the root file `TASA.lean` imports the original formal corpus. The toolchain and Mathlib version are specified in `lean-toolchain` and `lakefile.toml`; exact transitive revisions are recorded in `lake-manifest.json`. A clean reproduction should remove the project build directory `.lake/build` before building. The historical CI run used incremental build caching. Clean project reproduction #1 subsequently succeeded with locked dependencies. See CERTIFICATION.md for the immutable verified snapshot and run links. Verify the source and configuration with `sha256sum -c SOURCE-SHA256.txt`.

## Navigation

- [Declaration index](THEOREM-INDEX.md): exact source locations.
- [Certification](CERTIFICATION.md): verification and scope.
- [Composition audit](RELEASE-AUDIT.md): correspondence with TASA 6.1.
- [Citation](CITATION.cff): attribution.
- [Changelog](CHANGELOG.md): release history.
- [License](LICENSE): software reuse.

## Citation

Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Formal Mathematical Corpus*, mathematical source snapshot 253d030c66313031f3bf8909657442b08eaa082a, 2026.

For the extended corpus, cite Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Formal Mathematical Corpus*, extended source snapshot [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7), 2026. TASA 6.2 and Appendices X–Y are available in the v1.1.0 publication package.
