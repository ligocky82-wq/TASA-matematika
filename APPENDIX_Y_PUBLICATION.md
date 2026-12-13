# TASA 6.2 — Appendix Y: formal publication record

**Author:** Marek Ligocký  
**Date:** 2026-12-09  
**Status:** Public technical record; not a peer-reviewed publication.

## Principal certified declaration

[`TASA.AppendixY.Final.constructive_audit`](https://github.com/ligocky82-wq/TASA-matematika/blob/1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7/TASA/AppendixYFinal.lean) is the unified result of the ten-module Appendix Y architecture.

The construction starts with the original integer orbit and closing modules of the frozen TASA corpus. It selects the next generator by the least address greater than one sharing the unit closure 2 with the current register. The resulting sequence enumerates every prime exactly once in increasing order.

At each finite horizon the generated register gives the exact prime indicator and exact prime count. The native prefix, capacity and phase residue obey exact transport laws, and the transition at the next prime square compensates for the newly retained generator. These statements require neither the Riemann hypothesis nor analytic zero data as inputs.

The confrontation witnesses establish specific losses of information under scalar, fixed-period and strip-zero observations. The latter is realized by the actual finite Euler-product extensions of the L-series of the Pell registers 30 and 210. Full formal power-series coefficients remain recoverable.

## Certification and reproducibility

- Frozen baseline: `ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6`.
- Certified source: `1cc5a76ac73ca4a6b7fc7ac9a45fc8dd69199ec7`.
- [Standard verification: successful](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224577).
- [Clean reproduction for this exact source](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48377224429): SUCCESS; all eleven independently computed SHA-256 entries match the CI output.
- New source inventory: 10 Lean modules, 160 theorem declarations, 42 definitions, 1 structure, 1763 lines by the counting rule in CERTIFICATION_Y.md.
- The principal declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.

See CERTIFICATION_Y.md, SOURCE-Y-GIT-BLOBS.txt and APPENDIX_X_Y_CONCORDANCE.md. For reproduction use the exact source commit above and pinned Lean/Mathlib v4.19.0.

## Scope

The result establishes constructive redundancy of analytic inputs for the explicitly certified tasks of exact prime generation, reconstruction, finite count and internal phase control. The zero-set collision establishes non-injectivity for the class of filtered product images, not for the normalized zeta function with all its defining data. The internal phase bound is not the RH-equivalent uniform asymptotic error bound relative to the logarithmic integral. No proof or refutation of RH or world-priority claim is made. Holomorphic continuation and equality of zero multiplicities are not certified in the present corpus.

The original TASA 6.2 book, Appendix X and original mathematical source modules remain unchanged. The new source is isolated on the Appendix Y branch.

## Publication package

See [PUBLICATION-PACKAGE.md](PUBLICATION-PACKAGE.md), [declaration index](THEOREM-INDEX-Y.md), and [PDF manifest](docs/README.md). The three PDFs are in [docs](docs/README.md), with verified SHA-256 digests. See the [v1.1.0 release and downloads](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.1.0) for the frozen publication package. Appendix X is supplied as a manuscript. The Lean source in this release is the frozen corpus plus the ten Appendix Y modules; the separate Appendix X Lean development is not included in this tag.
