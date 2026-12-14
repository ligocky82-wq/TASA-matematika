# TASA — Typed Audit of Mixed Mathematical Apparatus

### Na počátku je slovo / Geneze aritmetického programu

**Author:** Marek Ligocký  
**Current certified mathematical source:** [7c6c4ee](https://github.com/ligocky82-wq/TASA-matematika/commit/7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504) · [G.1–G.7 certificate](CERTIFICATION_GENEZE.md) · [new declaration index](THEOREM-INDEX-GENEZE.md)  
**Previous published edition:** [v1.3.1](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.1) — [TASA 6.3 PDFs](docs/edition-6.3/README.md).

The default branch now contains the complete buildable root corpus, the separate locked Appendix X extension, and the publication documents. The certified mathematical source is preserved byte for byte.

## Lean Complete — for media and AI verification / Pro média a AI kontrolu

**Complete unified formal corpus:** 53 Lean files · 12,820 physical source lines · 470,202 UTF-8 bytes (459.18 KiB) · Lean 4.19.0 / Mathlib v4.19.0.

[**Open Lean Complete**](https://github.com/ligocky82-wq/TASA-matematika/tree/lean-complete) · [**Certified source — immutable commit**](https://github.com/ligocky82-wq/TASA-matematika/tree/d9be16de0f7cf5ee5a1a336de063b5c92c4883e6) · [**Certificate**](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/CERTIFICATION-LEAN-COMPLETE.md) · [**AI review guide**](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/AI-REVIEW.md) · [**Machine-readable source index (JSON)**](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/AI-SOURCE-INDEX.json) · [**Clean verification log**](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49338755709).

All three verification workflows passed on the certified commit. The original 50 Lean files (12,584 lines) are preserved unchanged. The unified project integrates the audit framework, Appendices X, Y, Z, Geneze G.1–G.7, and 21 cross-module concordance theorems (LC1–LC10). The clean audit recorded 203 successful explicit axiom-dependency reports; no project-specific axioms or unfinished proof placeholders were found in the checked source. Lean's standard logical foundations remain in use.

### For media / Pro média

TASA is Marek Ligocký's generative mathematical framework and formal audit of mathematical representations. It starts with empty and unit words, classifies the admissible reversible additive generator, derives its determinant phase and connects modular closure, prime genealogy, finite prediction and inverse reconstruction. The generator is uniquely determined **within the stated admissibility conditions**, without a freely adjustable generator coefficient. The formal statements are independently reproducible; Lean verification is distinct from historical priority or peer review.

Česky: TASA je genealogický matematický aparát a audit matematických reprezentací. Z prázdného a jednotkového slova a explicitních konstrukčních podmínek odvozuje jednoznačný generátor, determinantovou fázi a návazné aritmetické konstrukce. Matematický korpus je veřejný, strojově ověřený a reprodukovatelný. Pro mediální orientaci jsou níže uvedeny knihy a přílohy; přesný rozsah tvrzení určují formální důkazy a certifikát.

### For AI-assisted independent review / Pro nezávislou AI kontrolu

Do not paste all 12,820 lines into a single prompt. Start with the [AI review guide](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/AI-REVIEW.md) and the [JSON index](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/AI-SOURCE-INDEX.json), which enumerates **all 53 source files** with immutable raw URLs, exact sizes, line counts and Git blob identifiers.

| Review block | Files | Lines |
|---|---:|---:|
| TASA audit core and witnesses | 18 | 5,375 |
| Appendix X | 20 | 4,108 |
| Appendix Y | 10 | 1,763 |
| Appendix Z | 1 | 646 |
| Geneze G.1–G.7 | 1 | 692 |
| Lean Complete concordance | 3 | 236 |
| **Total** | **53** | **12,820** |

Review one module at a time; split large files into theorem-sized ranges if needed, follow imports and retain the exact hypotheses. The download is small (about 470 kB of Lean text), but the token budget depends on the AI model. The full repository archive also includes PDFs; the Lean toolchain and Mathlib build dependencies are separate downloads. [**Download Lean source-only ZIP (161,780 bytes / 158 KiB)**](https://github.com/ligocky82-wq/TASA-matematika/releases/download/lean-complete-v1.0.0/TASA-Lean-Complete-v1.0.0-source.zip) · [SHA-256 manifest](https://github.com/ligocky82-wq/TASA-matematika/blob/lean-complete-v1.0.0/SOURCE-LEAN-COMPLETE-SHA256.txt) · [**Lean Complete v1.0.0 release**](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/lean-complete-v1.0.0).

AI assessment is a reading aid, not a substitute for checking proof terms with Lean. For reproducible verification, use the commands in the [complete guide](https://github.com/ligocky82-wq/TASA-matematika/blob/7fe0045a09a3b8643648fb36af9abf304797e0bc/LEAN-COMPLETE.md). Report exact declaration names and any unreviewed sources.

## New results: Geneze G.1–G.7

| Block | Result |
|---|---|
| G.1 | Exact rational genealogy; injective density and recovery of prime generators. |
| G.2 | Native convolution inversion; complementary branch normalization and difference operator. |
| G.3 | Common strip zero set for finite choices of branch factors, with actual L-series branch identities. |
| G.4 | Opposite integer phase contributions and exact paired residue balance. |
| G.5 | Eventual unit coefficients and persistent spectral tail at common zeros. |
| G.6 | Exact prime classification by a corrected product-pair readout, for arbitrary addresses. |
| G.7 | Pell full-tick and branch phase compensation identities, summarized by 1,0,1. |

[Source module](TASA/GenezeDual.lean) · [51 theorem declarations / 15 definitions](THEOREM-INDEX-GENEZE.md) · [17 axiom-dependency reports; all three workflows passed](CERTIFICATION_GENEZE.md).

## Read the work

| Publication | Main subject | PDF / source |
|---|---|---|
| TASA 6.3 | Generative algebra, reconstruction and transfer defects | [PDF](docs/edition-6.3/TASA_6.3_FINAL.pdf) · [editorial audit](EDITORIAL-6.3.md) |
| Appendix X | Arithmetic phase and prime genesis | [PDF](docs/edition-6.3/TASA_6.3_Priloha_X.pdf) · [Lean extension](extensions/TASAAppendixX) |
| Appendix Y | Constructive arithmetic and analytical comparison | [PDF](docs/edition-6.3/TASA_6.3_Priloha_Y.pdf) · [certificate](CERTIFICATION_Y.md) |
| Appendix Z | Raster dynamics, prediction and inverse reconstruction | [PDF](docs/edition-6.3/TASA_6.3_Priloha_Z.pdf) · [certificate](CERTIFICATION_Z.md) |
| Geneze G.1–G.7 | Rational genealogy, compensation and paired classification | [Formal source](TASA/GenezeDual.lean) · [certificate](CERTIFICATION_GENEZE.md) |

The new manuscript and Judita narration are separate editorial deliverables. The existing published PDFs remain unchanged.

## Research overview and principal results

TASA develops a generative and reconstruction framework connecting arithmetic, geometry, algebra, discrete calculus, prime-number distribution and information preservation. Its construction proceeds from a specified unit renewal rule to the orientation, arithmetic phase, discrete ticks, and periodic structures of its integer generator.

- Exact construction of arbitrary finite periods through Pell closing modules.
- Complete and ordered prime generation through periodic closure.
- Hierarchical differentiation, capacity and phase transport, sharp finite mask horizons, inverse reconstruction and geometric information criteria.
- Faithful formal coefficient transport and explicit information-loss witnesses under selected observations.
- Constructive arithmetic independent of zeta-zero inputs for exact prime generation, classification and counting.

The unified [Appendix Y constructive audit](TASA/AppendixYFinal.lean) and [new Geneze module](TASA/GenezeDual.lean) record the exact mathematical statements and hypotheses.

## Reproduce the certified source

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout 7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504
lake exe cache get
rm -rf .lake/build
lake build TASA
lake env lean -DwarningAsError=true TASA/GenezeDual.lean
```

Lean 4.19.0 and Mathlib v4.19.0 are pinned. The separate Appendix X extension is built from `extensions/` against its own unchanged lock; see [extension guide](extensions/README.md). [SHA-256 manifest](SOURCE-GENEZE-SHA256.txt).

## Documentation and archive

[Original theorem index](THEOREM-INDEX.md) · [Y index](THEOREM-INDEX-Y.md) · [Z index](THEOREM-INDEX-Z.md) · [G index](THEOREM-INDEX-GENEZE.md) · [GenesisRoot certificate](CERTIFICATION_GENESIS_ROOT.md) · [X–Y concordance](APPENDIX_X_Y_CONCORDANCE.md) · [composition audit](RELEASE-AUDIT.md).

Historical overviews: [TASA 6.2](docs/README-TASA-6.2.md), [Appendix X](docs/README-Appendix-X.md), [Appendix Y](docs/README-Appendix-Y.md). Previous [releases](https://github.com/ligocky82-wq/TASA-matematika/releases) remain available. [Changelog](CHANGELOG.md) · [citation](CITATION.cff) · [MIT software license](LICENSE).
