# TASA — Typed Audit of Mixed Mathematical Apparatus

**Author:** Marek Ligocký  
**Latest release:** [v1.1.0 — Formal Mathematical Corpus and Appendix Y](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0)  
**Default-branch baseline:** v1.0.0 (unchanged source)  
**Reference manuscripts for v1.1.0:** TASA 6.2 and Appendices X–Y

TASA studies the preservation and loss of mathematical operations under changes of representation. Its formal corpus brings together a discrete unit-word genesis, Pell-type recurrence, exact modular returns, reconstruction of integral bases, and typed transfer defects, with explicit witness constructions and compositional bridges.

The guiding distinction is between a faithful transport of operations and a readout that preserves only part of the original structure. The repository provides reproducible Lean 4 proofs of the statements encoded in its source.

## Current extended corpus (Appendix Y)

The default branch preserves the original 461-declaration mathematical source. The [public Appendix Y branch](https://github.com/ligocky82-wq/TASA-matematika/tree/appendix-y-rh-audit-20261209) contains the complete extended corpus.

| Metric | v1.0.0 | Added by Appendix Y | Combined |
|---|---:|---:|---:|
| Theorem/lemma declarations | 461 | 160 | **621** |
| Definitions and constructions | 212 | 43 | **255** |
| Lean files (including root) | 17 | 10 | **27** |
| Source lines | 5048 | 1783 including root import lines | **6831** |

Both the [standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429) passed for the exact extended source commit [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7). See the [extended README](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/README.md), [certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/CERTIFICATION_Y.md), [declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/THEOREM-INDEX-Y.md), and [publication package](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/PUBLICATION-PACKAGE.md). Download the complete, immutable [v1.1.0 release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0) or open the [three PDFs and checksum manifest](https://github.com/ligocky82-wq/TASA-matematika/tree/v1.1.0/docs). The original [v1.0.0 release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.0.0) remains unchanged.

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

The root file `TASA.lean` imports the complete formal corpus. The toolchain and Mathlib version are specified in `lean-toolchain` and `lakefile.toml`; exact transitive revisions are recorded in `lake-manifest.json`. A clean reproduction should remove the project build directory `.lake/build` before building. The historical CI run used incremental build caching. Clean project reproduction #1 subsequently succeeded with locked dependencies. See CERTIFICATION.md for the immutable verified snapshot and run links. Verify the source and configuration with `sha256sum -c SOURCE-SHA256.txt`.

## Navigation

- [Declaration index](THEOREM-INDEX.md): exact source locations.
- [Certification](CERTIFICATION.md): verification and scope.
- [Composition audit](RELEASE-AUDIT.md): correspondence with TASA 6.1.
- [Citation](CITATION.cff): attribution.
- [Changelog](CHANGELOG.md): release history.
- [License](LICENSE): software reuse.

## Citation

Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Formal Mathematical Corpus*, mathematical source snapshot 253d030c66313031f3bf8909657442b08eaa082a, 2026.

TASA 6.2 and Appendices X–Y are prepared separately; see the extended branch publication manifest.
