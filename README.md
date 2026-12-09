# TASA — Typed Audit of Mixed Mathematical Apparatus

**Author:** Marek Ligocký  
**Formal mathematical corpus:** [v1.1.0 release and downloads](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0)  
**Reference manuscripts:** TASA 6.2 and Appendices X–Y (December 2026)

TASA studies the preservation and loss of mathematical operations under changes of representation. Its formal corpus brings together a discrete unit-word genesis, Pell-type recurrence, exact modular returns, reconstruction of integral bases, and typed transfer defects, with explicit witness constructions and compositional bridges.

The guiding distinction is between a faithful transport of operations and a readout that preserves only part of the original structure. The repository provides reproducible Lean 4 proofs of the statements encoded in its source.

## Mathematical core

- Unit words and the update of increment and total yield the integer step `T(x,y) = (x+2y,x+y)` under the specified renewal rule.
- The quadratic form `Q(x,y) = x² − 2y²` changes sign under T; the full tick P = T² preserves Q.
- For Pⁿe = (xₙ,yₙ), e = (1,0), the closing module is Nₙ = gcd(xₙ−1,yₙ). Its exact return order is n for n ≥ 1.
- The normalized closing vectors yield integral reconstruction bases and a composition law for changes of basis.
- For linear insertion i and readout p with pi = I, the compressed composition defect is pA(I−ip)Bi. The history module records the propagation of hidden contributions.
- The witness registry W0–W16 includes finite cycles, interpolation, projected products, history, holonomy, commutators, incidence, discrete differentiation, local rounding, Gram energy, derivations, tensor transport, spectra, finite fields of states, rational brackets, Euler readouts and discrete calculus.

## Verified source inventory

| Metric | Frozen v1.0.0 | Appendix Y | Combined |
|---|---:|---:|---:|
| Theorem/lemma declarations | 461 | 160 | **621** |
| Definitions and other explicit constructions | 212 | 43 | **255** |
| Lean source files (including root) | 17 | 10 | **27** |
| Source lines | 5048 | 1763 + 20 root import lines | **6831** |

Lean 4.19.0 / Mathlib v4.19.0. Counts follow the source-level rules in the two certificates. They include auxiliary declarations, not independent discoveries.

The original v1.0.0 release is unchanged. The extended source snapshot [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7) passed [standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429). All eleven SHA-256 entries for the added source modules and root match the clean workflow.

## Appendix Y: constructive arithmetic and information-loss audit

- Complete and unique ordered prime generation via Pell closing modules.
- Exact finite-horizon prime classification and counting, capacity, phase residue and split history.
- Faithful formal power-series coefficient transport and Dirichlet-series Euler-factor composition.
- Explicit non-injectivity witnesses for scalar, fixed-period and strip-zero observations; in particular, the filtered images of moduli 30 and 210.
- The unified theorem [`TASA.AppendixY.Final.constructive_audit`](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) certifies fourteen properties without assuming RH or using zeta-zero data as inputs. This establishes constructive sufficiency for the stated tasks, not a proof or disproof of RH.

All 17 original witness blocks are represented; K1–K30 have partial and full counterparts as recorded in RELEASE-AUDIT.md. See [Appendix Y certificate](CERTIFICATION_Y.md), [Appendix Y index](THEOREM-INDEX-Y.md), and [X–Y concordance](APPENDIX_X_Y_CONCORDANCE.md).

## Reproduce

Install Lean via [elan](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout v1.1.0
# For the original release only: git checkout v1.0.0
# Do not run lake update: the dependency manifest is pinned.
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

The root file `TASA.lean` imports the complete formal corpus. The toolchain and Mathlib version are specified in `lean-toolchain` and `lakefile.toml`; exact transitive revisions are recorded in `lake-manifest.json`. A clean reproduction should remove the project build directory `.lake/build` before building. The historical CI run used incremental build caching. Clean project reproduction #1 subsequently succeeded with locked dependencies. See CERTIFICATION.md for the immutable verified snapshot and run links. Verify the full extended source and pinned dependencies with `sha256sum -c SOURCE-v1.1.0-SHA256.txt`; the original manifest SOURCE-SHA256.txt belongs to v1.0.0 (its root file differs because imports were added).

## Navigation

- [Original declaration index](THEOREM-INDEX.md) and [Appendix Y index](THEOREM-INDEX-Y.md): exact source locations.
- [Publication package](PUBLICATION-PACKAGE.md): release checklist and assets.
- [Manuscript manifest](docs/README.md): three unchanged PDFs and their SHA-256 checksums.
- [Certification](CERTIFICATION.md): verification and scope.
- [Composition audit](RELEASE-AUDIT.md): correspondence with TASA 6.1.
- [Citation](CITATION.cff): attribution.
- [Changelog](CHANGELOG.md): release history.
- [License](LICENSE): software reuse.

## Citation

Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Formal Mathematical Corpus*, extended mathematical source snapshot 1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7, 2026.

Appendix X is supplied as a manuscript. The Lean source in this release is the frozen corpus plus the ten Appendix Y modules; the separate Appendix X Lean development is not included in this tag.
