# TASA — Typed Audit of Mixed Mathematical Apparatus

### Generative Phase, Structural Differentiation and Mathematical Reconstruction

**Author:** Marek Ligocký  
**Current certified edition:** [v1.3.0 — Genesis Root and expanded Appendix Z](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0) · [Lean source](https://github.com/ligocky82-wq/TASA-matematika/tree/v1.3.0/TASA) · [Release notes](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/RELEASE-v1.3.0.md)

**Start here:** use the v1.3.0 tag to read or build the current corpus. This default branch (`main`) is the public index and retains the original mathematical baseline; cloning it without checking out the tag does not give you the expanded corpus.

## Read the work

| Publication | Main subject | PDF | Source and verification |
|---|---|---|---|
| TASA 6.2 · [Overview](docs/README-TASA-6.2.md) | Generative algebra, reconstruction and transfer defects | [Download (171 pp.)](https://github.com/ligocky82-wq/TASA-matematika/releases/download/v1.1.0/TASA_6.2_FINAL.pdf) | [Core](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/TASA/Core.lean) · [Original corpus certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.0.0/CERTIFICATION.md) |
| Appendix X · [Overview](docs/README-Appendix-X.md) | Arithmetic phase, generative time and prime genesis | [Download (52 pp.)](https://github.com/ligocky82-wq/TASA-matematika/releases/download/v1.1.0/TASA_6.2_Priloha_X_FINAL.pdf) | [Separate Lean source, pinned commit](https://github.com/ligocky82-wq/TASA-matematika/tree/372d5291f27cbd5cf10b40305b0663b7921282f4/extensions/TASAAppendixX) · [X–Y concordance](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/APPENDIX_X_Y_CONCORDANCE.md) |
| Appendix Y · [Overview](docs/README-Appendix-Y.md) | Constructive arithmetic and the audit of analytical necessity | [Download (17 pp.)](https://github.com/ligocky82-wq/TASA-matematika/releases/download/v1.1.0/TASA_6.2_Priloha_Y_FINAL.pdf) | [Lean entry point](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/TASA/AppendixYFinal.lean) · [Certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/CERTIFICATION_Y.md) |
| **Appendix Z · current expanded edition** | Raster dynamics, prediction horizon, inverse reconstruction and phase data (Z.1–Z.15) | [Download (12 pp.)](https://github.com/ligocky82-wq/TASA-matematika/releases/download/v1.3.0/TASA_6.2_Priloha_Z_ROZSIRENA.pdf) | [Manuscript text](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/docs/APPENDIX_Z.md) · [Lean source](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/TASA/AppendixZ.lean) · [Certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/CERTIFICATION_Z.md) |
| GenesisRoot | Unit-word genesis, admissible updates and the verified connection to Core | — | [Lean source](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/TASA/GenesisRoot.lean) · [Certificate](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/CERTIFICATION_GENESIS_ROOT.md) |

The separate Appendix X Lean development is **not** bundled with v1.3.0. The book and Appendices X and Y retain their unchanged v1.1.0 PDFs. For checksums see the [manuscript manifest](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/docs/README.md).

## Research overview

TASA develops a unified generative and reconstruction framework connecting arithmetic, geometry, algebra, discrete calculus, prime-number distribution and information preservation.

Starting from unit differentiation and a specified integer renewal rule, the framework derives geometric orientation, arithmetic phase, discrete generative ticks and exact periodic structures.

A central research contribution is the constructive function of mathematical differences, asymmetries and residues. TASA establishes concrete mathematical identities in which these quantities encode orientation, preserve generative history, enable reconstruction and participate in hierarchical structural differentiation.

The research connects selected mathematical constructions historically associated with Euclid, Theon, Pell, Newton, Euler, Liouville, Dedekind and Riemann through explicit algebraic identities, reconstruction maps and operational audits.

## Principal results

- Derivation of arithmetic phase and discrete generative ticks within the specified update class.
- Geometric interpretation of integer incommensurability and determinant orientation.
- Exact construction of arbitrary finite periods through Pell closing modules.
- A verified connection from GenesisRoot to Core, including the determinant phase under the stated update hypotheses.
- Complete and ordered generation of prime numbers through periodic closure, without a predefined prime list.
- Hierarchical differentiation of the arithmetic carrier through modular refinement.
- Exact laws governing capacity, phase residues and their transport, and the sharp finite prediction horizon.
- Appendix Z.13–Z.15: inverse reconstruction, a geometric information-loss example, and criteria for the phase data needed to recover capacity or the full occupancy mask.
- Reconstruction of discrete occupancy from residue histories.
- Identification of hidden structural contributions under mathematical projection.
- Explicit counterexamples to operational preservation under selected mathematical representations.
- Constructive redundancy of the Riemann hypothesis as an input for exact prime generation, classification and counting.

The unified theorem [TASA.AppendixY.Final.constructive_audit](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) certifies fourteen properties. Its constructive sufficiency result is distinct from deciding the classical asymptotic statement of RH.

## Mathematical core

- Unit words and the update of increment and total yield the integer step `T(x,y) = (x+2y,x+y)` under the specified renewal rule.
- The quadratic form `Q(x,y) = x² − 2y²` changes sign under T; the full tick P = T² preserves Q.
- For Pⁿe = (xₙ,yₙ), e = (1,0), the closing module is Nₙ = gcd(xₙ−1,yₙ). Its exact return order is n for n ≥ 1.
- The normalized closing vectors yield integral reconstruction bases and a composition law for changes of basis.
- For linear insertion i and readout p with pi = I, the compressed composition defect is pA(I−ip)Bi. The history module records the propagation of hidden contributions.
- The witness registry W0–W16 includes finite cycles, interpolation, projected products, history, holonomy, commutators, incidence, discrete differentiation, local rounding, Gram energy, derivations, tensor transport, spectra, finite fields of states, rational brackets, Euler readouts and discrete calculus.

## Verify and reproduce v1.3.0

The certified mathematical source is [`f4413fe`](https://github.com/ligocky82-wq/TASA-matematika/commit/f4413fe41b05c2202299446317e30176cfdb6009). Its [standard Lean verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958516) and [clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48974958498) both passed. The [publication commit `f9658ce`](https://github.com/ligocky82-wq/TASA-matematika/commit/f9658ceeb1e925e92a1587f6facbbe2102906b1e) adds publication files without changing those sources or dependencies.

Install Lean via [elan](https://github.com/leanprover/elan). The corpus uses Lean 4.19.0 and Mathlib v4.19.0. Do not run `lake update`: dependency revisions are pinned.

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout v1.3.0
lake exe cache get
rm -rf .lake/build    # For a clean project build
lake build TASA
lake env lean -DwarningAsError=true TASA.lean
```

[Appendix Z declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/THEOREM-INDEX-Z.md) · [Appendix Y declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.3.0/THEOREM-INDEX-Y.md) · [Original declaration index](THEOREM-INDEX.md)

## Archive

- [v1.2.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.2.0) · [Original Appendix Z PDF (9 pp., Z.1–Z.12)](https://github.com/ligocky82-wq/TASA-matematika/releases/download/v1.2.0/TASA_6.2_Priloha_Z_FINAL.pdf).
- [v1.1.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0) · Formal corpus with Appendix Y, and first publication of the book and Appendices X–Y PDFs.
- [v1.0.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.0.0) · Original formal corpus.

## Citation and license

Marek Ligocký, *TASA — Typed Audit of Mixed Mathematical Apparatus: Genesis Root and expanded Appendix Z*, [v1.3.0](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0), 2026. See [CITATION.cff](CITATION.cff), [changelog](CHANGELOG.md) and [MIT software license](LICENSE).
