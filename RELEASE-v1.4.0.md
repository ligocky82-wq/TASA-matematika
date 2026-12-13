# v1.4.0 — Geneze aritmetického programu

Marek Ligocký · 2026-12-13

The new G.1–G.7 formal module completes the checked mathematical extension of the TASA 6.3 baseline. It adds 51 theorem declarations and 15 definitions and connects rational genealogy, branch normalization, common strip zero sets, paired phase compensation, coefficient reconstruction and exact product-pair classification.

All three verification runs on the mathematical source [7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504](https://github.com/ligocky82-wq/TASA-matematika/commit/7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504) succeeded: [standard](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175966), [clean](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175962), [dedicated G audit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175994). The integrated release preserves those mathematical sources and pinned configurations without changes. The historical Appendix X development remains included with its own pinned base.

Read [CERTIFICATION_GENEZE.md](https://github.com/ligocky82-wq/TASA-matematika/blob/main/CERTIFICATION_GENEZE.md), [declaration index](https://github.com/ligocky82-wq/TASA-matematika/blob/main/THEOREM-INDEX-GENEZE.md), and [source](https://github.com/ligocky82-wq/TASA-matematika/blob/7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504/TASA/GenezeDual.lean).

The 1,0,1 signature summarizes the formally checked Pell and branch compensation identities. The analytical comparison preserves the common zero set under finite branching; the source states the exact scope.

The TASA 6.3 PDFs are retained as previously published. The new Geneze manuscript and narration require a separate editorial update to their certification statements; they are not attached to this mathematical release.
