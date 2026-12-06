# Incremental Lean verification

Baseline: CI 64, commit c3fea09886282290acdc7ac6bce28cb8bf4356f2, 293 public theorem declarations.
No proof body was changed by this migration.

- TASA/Core.lean: original core through MetaBridges.
- TASA/W10Rank.lean: costly rank certificates and conjugation.
- TASA/W11.lean: independent polarity certificate; imports Core, not W10Rank.
- TASA/MetaPellW11.lean: Pell quotient bridges.
- TASA.lean: integration import root.

The first modular build is cold. Subsequent builds restore Lake artifacts, then Lake checks dependency traces and rebuilds affected modules. A clean checkout without cache remains supported. All local Lean files are scanned for unfinished proofs and custom assumptions; warningAsError remains enabled. The module dependency graph is not itself a proof of witness independence.
