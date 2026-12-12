# TASA — Typed Audit of Mixed Mathematical Apparatus

**Author:** Marek Ligocký  
**Published baseline:** [v1.2.0 release and downloads](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.2.0)  
**Edition:** GenesisRoot and expanded Appendix Z ([v1.3.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0))  
**Editorial edition:** TASA 6.3 and Appendices X–Z — [PDFs and audit](docs/edition-6.3/README.md) · [certification](EDITORIAL-6.3.md)

TASA studies the preservation and loss of mathematical operations under changes of representation. Its formal corpus brings together a discrete unit-word genesis, Pell-type recurrence, exact modular returns, reconstruction of integral bases, and typed transfer defects, with explicit witness constructions and compositional bridges.

The guiding distinction is between a faithful transport of operations and a readout that preserves only part of the original structure. The repository provides reproducible Lean 4 proofs of the statements encoded in its source.

## Generative architecture — editorial edition 6.3

The mathematical exposition follows **GenesisRoot → Core → Appendix X → Appendix Y → Appendix Z**. Root establishes the unit-word construction and canonical update within its classified domain; Core develops exact transport and reconstruction; X develops the arithmetic phase and carrier; Y develops constructive arithmetic and the comparison of analytical readouts; Z develops forward and inverse raster evolution and the phase information required for reconstruction. The [editorial concordance](EDITORIAL-6.3.md) identifies the existing formal anchors for this order.

## Mathematical core

- Unit words and the update of increment and total yield the integer step `T(x,y) = (x+2y,x+y)` under the specified renewal rule.
- The quadratic form `Q(x,y) = x² − 2y²` changes sign under T; the full tick P = T² preserves Q.
- For Pⁿe = (xₙ,yₙ), e = (1,0), the closing module is Nₙ = gcd(xₙ−1,yₙ). Its exact return order is n for n ≥ 1.
- The normalized closing vectors yield integral reconstruction bases and a composition law for changes of basis.
- For linear insertion i and readout p with pi = I, the compressed composition defect is pA(I−ip)Bi. The history module records the propagation of hidden contributions.
- The witness registry W0–W16 includes finite cycles, interpolation, projected products, history, holonomy, commutators, incidence, discrete differentiation, local rounding, Gram energy, derivations, tensor transport, spectra, finite fields of states, rational brackets, Euler readouts and discrete calculus.

## Historical source inventory through v1.1.0

| Metric | Frozen v1.0.0 | Appendix Y | Combined |
|---|---:|---:|---:|
| Theorem/lemma declarations | 461 | 160 | **621** |
| Definitions and other explicit constructions | 212 | 43 | **255** |
| Lean source files (including root) | 17 | 10 | **27** |
| Source lines | 5048 | 1763 + 20 root import lines | **6831** |

Lean 4.19.0 / Mathlib v4.19.0. Counts follow the source-level rules in the two certificates. The inventory includes supporting declarations.

The original v1.0.0 release is unchanged. The extended source snapshot [1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7](https://github.com/ligocky82-wq/TASA-matematika/tree/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7) passed [standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429). All eleven SHA-256 entries for the added source modules and root match the clean workflow.

## Appendix Y: constructive arithmetic and information-loss audit

- Complete and unique ordered prime generation via Pell closing modules.
- Exact finite-horizon prime classification and counting, capacity, phase residue and split history.
- Faithful formal power-series coefficient transport and Dirichlet-series Euler-factor composition.
- Explicit non-injectivity witnesses for scalar, fixed-period and strip-zero observations; in particular, the filtered images of moduli 30 and 210.
- The unified theorem [`TASA.AppendixY.Final.constructive_audit`](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) certifies fourteen properties without assuming RH or using zeta-zero data as inputs. The certified construction makes RH and zeta-zero data redundant as inputs for exact finite prime generation, classification and counting.

All 17 original witness blocks are represented; K1–K30 have partial and full counterparts as recorded in RELEASE-AUDIT.md. See [Appendix Y certificate](CERTIFICATION_Y.md), [Appendix Y index](THEOREM-INDEX-Y.md), and [X–Y concordance](APPENDIX_X_Y_CONCORDANCE.md).

## Certified extension: GenesisRoot and Appendix Z.1–Z.15

The independent [GenesisRoot](TASA/GenesisRoot.lean) starts from unit words and derives parity, the obstruction to additive scalar readout, and uniqueness of the canonical generator among additive pair updates satisfying the stated first activation, accumulation, full reversibility and nonconstant renewal conditions. Core is connected through GR_core_step and GR_core_form, and its phase invariant follows from the root. No project-specific trusted assumptions are declared.

[Appendix Z](docs/APPENDIX_Z.md) establishes the sharp finite prediction horizon, exact density and geometric transport, inverse hierarchical reconstruction (Z.13), an equal-span geometric information-loss witness (Z.14), and necessary and sufficient phase information for capacity versus full-mask reconstruction (Z.15). These are exact structural laws of the arithmetic raster.

| Extension relative to published v1.2.0 | Theorems | Definitions |
|---|---:|---:|
| GenesisRoot | 25 | 11 |
| Core links | 2 | 0 |
| Z.13–Z.15 | 17 | 4 |
| Total new declarations | 44 | 15 |

The expanded Appendix Z module contains 49 theorems, 14 definitions and 646 lines. The independently certified root contains 25 theorems, 11 definitions and 292 lines. Counts include auxiliary declarations.

[Certified mathematical source](https://github.com/ligocky82-wq/TASA-matematika/commit/f4413fe41b05c2202299446317e30176cfdb6009) — [standard verification PASS](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958516) and [clean reproduction PASS](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498), Lean 4.19.0 / Mathlib v4.19.0. See [root certificate](CERTIFICATION_GENESIS_ROOT.md), [expanded Z certificate](CERTIFICATION_Z.md), [Z declaration index](THEOREM-INDEX-Z.md), and [release notes](RELEASE-v1.3.0.md). [Expanded Appendix Z PDF](docs/TASA_6.2_Priloha_Z_ROZSIRENA.pdf). The published v1.2.0 remains unchanged.

## Reproduce

Install Lean via [elan](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
# Verified expanded mathematical source:
git checkout f4413fe41b05c2202299446317e30176cfdb6009
# For the original release only: git checkout v1.0.0
# Do not run lake update: the dependency manifest is pinned.
lake exe cache get
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

The root file `TASA.lean` imports the complete formal corpus. The toolchain and Mathlib version are specified in `lean-toolchain` and `lakefile.toml`; exact transitive revisions are recorded in `lake-manifest.json`. A clean reproduction should remove the project build directory `.lake/build` before building. The historical CI run used incremental build caching. Clean project reproduction #1 subsequently succeeded with locked dependencies. See CERTIFICATION.md for the immutable verified snapshot and run links. For this expanded source, use the checksum artifact linked in CERTIFICATION_Z.md. SOURCE-v1.1.0-SHA256.txt and SOURCE-SHA256.txt apply only to their corresponding historical releases.

## Navigation

- [Original declaration index](THEOREM-INDEX.md) and [Appendix Y index](THEOREM-INDEX-Y.md): exact source locations.
- [Publication package](PUBLICATION-PACKAGE.md): release checklist and assets.
- [Manuscript manifest](docs/README.md): manuscript PDFs and their SHA-256 checksums.
- [Certification](CERTIFICATION.md): verification and scope.
- [Composition audit](RELEASE-AUDIT.md): correspondence with TASA 6.1.
- [Citation](CITATION.cff): attribution.
- [Changelog](CHANGELOG.md): release history.
- [License](LICENSE): software reuse.

## Citation

Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Formal Mathematical Corpus*, extended mathematical source snapshot 1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7, 2026.

The previously certified Appendix X Lean development is now included in `extensions/` on this editorial branch, with unchanged proof files and its dependency pinned to the certified v1.3.0 mathematical baseline. See [X certification concordance](extensions/certification/APPENDIX-CONCORDANCE.tsv) and [editorial manifest](EDITORIAL-6.3.md). Build the extension from `extensions/` using `lake exe cache get` and `lake build`. The historical v1.1.0 inventory above does not include Appendix Z or GenesisRoot.
