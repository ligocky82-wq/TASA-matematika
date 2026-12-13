# TASA v1.3.0 — Genesis Root and expanded Appendix Z

Author: Marek Ligocký
Status: mathematical certification completed; publication files for v1.3.0.
Tag: v1.3.0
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

## Expanded PDF

The expanded Czech manuscript is available as [TASA_6.2_Priloha_Z_ROZSIRENA.pdf](docs/TASA_6.2_Priloha_Z_ROZSIRENA.pdf) (12 A4 pages; 643868 bytes).
SHA-256:
```
7510496fb924ce00b2a2e0df88e8cdbb7c51f08be42b7a34d733ce80703b080a  TASA_6.2_Priloha_Z_ROZSIRENA.pdf
```

[Public GitHub release](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.0). Historical releases and the original Appendix Z PDF are preserved.
