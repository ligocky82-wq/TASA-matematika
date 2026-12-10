# TASA — Appendix Y

### Constructive Redundancy of the Riemann Apparatus

**Author:** Marek Ligocký  
**Formally certified edition:** 9 December 2026  
[Main research overview](../README.md) · [Read PDF](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/docs/TASA_6.2_Priloha_Y_FINAL.pdf) · [Download PDF](https://github.com/ligocky82-wq/TASA-matematika/raw/refs/tags/v1.1.0/docs/TASA_6.2_Priloha_Y_FINAL.pdf)

## Research objective

Appendix Y investigates mathematical necessity through an explicit constructive audit of prime-number distribution and its analytical representations.

The construction extends the generative arithmetic of Appendix X and establishes exact prime-number outputs without assuming the Riemann hypothesis (RH) or using zeta-zero data.

## Principal mathematical results

- Complete and unique ordered prime-number genesis.
- Exact prime classification and counting on every finite horizon.
- Exact capacity and phase-residue laws.
- Preservation of generative splitting history.
- Internal periodic residue bounds.
- Compensation at prime-square boundaries.
- Explicit information-loss counterexamples for selected scalar and fixed-period observations.
- Zero-set reconstruction obstructions for specified filtered Dirichlet images.
- Exact inversion of complete formal power-series coefficients.
- Derivation of the corresponding Dirichlet-series representation through finite Euler-factor composition in its stated domain.

## Constructive audit of mathematical necessity

Appendix Y establishes both constructive sufficiency and specific reconstruction obstructions. The generative arithmetic carrier produces the required exact outputs directly. Reduced observations are tested against the information necessary for reconstructing the original state.

The resulting theorem demonstrates constructive redundancy of RH as an input for the specified arithmetic operations. This is a constructive sufficiency result, distinct from deciding the classical asymptotic statement of RH. The zero-set obstruction concerns the specified filtered images, not the normalized zeta function itself.

## Unified formal theorem

[TASA.AppendixY.Final.constructive_audit](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) unifies fourteen properties covering arithmetic genesis, exact outputs, residue transport, reconstruction and analytical representation.

## Formal verification

| Metric | Appendix Y |
|---|---:|
| Theorem and lemma declarations | 160 |
| Definitions | 42 |
| Structure declarations | 1 |
| Lean modules | 10 |
| Source lines | 1,763 |
| Unified certified properties | 14 |

Standard verification and clean reproduction succeeded using Lean 4.19.0 and Mathlib 4.19.0. Counts are source declarations, including auxiliary results.

## Scientific significance

Appendix Y demonstrates how a complete generative construction can be used to audit the necessity of a mathematical representation. Its positive result is exact arithmetic reconstruction; its complementary result is the identification of concrete information-loss mechanisms in reduced representations. The methodology provides a general research direction for constructive audits of mathematical necessity.

## Publication and certification

- [Certification record](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/CERTIFICATION_Y.md)
- [Declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/v1.1.0/THEOREM-INDEX-Y.md)
- [Complete certified release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0)
- [Standard verification](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577)
- [Clean reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429)
- [Appendix X: generative arithmetic](README-Appendix-X.md)
