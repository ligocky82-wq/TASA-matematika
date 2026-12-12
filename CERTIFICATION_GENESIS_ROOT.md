# TASA — Genesis Root certification

Author: Marek Ligocký
Certification date: 2026-12-12
Status: verified source revision; development branch, not a new release.

## Certified revision

- Base: v1.2.0, commit 17cdbaafc8de5ba1b62982c6cddd7aa5c7c71038
- Verified source commit: [76d627902f03db0653e445940d44583d2f14e961](https://github.com/ligocky82-wq/TASA-matematika/commit/76d627902f03db0653e445940d44583d2f14e961)
- Branch: genesis-root-v1.3
- Lean 4.19.0; Mathlib v4.19.0
- GenesisRoot.lean Git blob: 7cf9077f89b54451ad23a82b7b7413bf3d4de124
- Core.lean Git blob: a30ff7196ba635ad393588fd3dba941c02783e34

## Formal scope

The initial datum is a unit word (empty or singleton). Count is represented by length; addition by concatenation. The root proves parity, information loss under additive scalar readout, and uniqueness of the canonical update among additive maps on the integral pair satisfying first activation, accumulation, bijectivity and nonconstant renewal of the first component. These conditions are explicit hypotheses of a classification theorem, not additional trusted declarations. The root does not claim that a bare alphabet uniquely determines arbitrary dynamics.

The canonical update induces the determinant phase, with the normalized anti-invariant quadratic form uniquely determined. Core retains its historical definitions and is connected by GR_core_step and GR_core_form; pell_invariant now uses root phase_transport. GenesisRoot imports only Mathlib, never Core or any other TASA module. The released Appendices X, Y, Z remain unchanged.

## Verification

| Check | Result |
|---|---|
| [Incremental build 48961873673](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48961873673) | PASS |
| [Clean reproduction 48961873578](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48961873578) | PASS |
| Source hygiene gate | PASS |
| Clean project build without project cache | PASS |
| Source checksum generation and upload | PASS |
| Printed dependency audit | 328 reports of dependencies; only propext, Classical.choice, Quot.sound |

There are no new trusted TASA declarations. The standard logical foundations of Lean/Mathlib remain in use. The 328 printed dependency reports are a subset of declarations, not an exhaustive dependency enumeration.

The clean-build [checksum artifact](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/48961873578/artifacts/16611913678) has ID 16611913678, size 1564 bytes, archive digest sha256:68e67ca90594b80495674cd5967d861ebb62cd40608331e979d4a5d40f220429, and expires 2027-03-12. Its certified source revision is fixed above.

## Inventory

GenesisRoot: 292 source lines, 25 theorems, 11 definitions including abbreviations. Core adds two linking theorems. Existing theorem statements and mathematical definitions are preserved. The new source is an extension of the released corpus, not a replacement of prior releases.

| Declaration kind | Source |
|---|---|
| abbrev | [`GWord`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L11) |
| def | [`Gzero`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L12) |
| def | [`Gone`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L13) |
| def | [`Gword`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L14) |
| theorem | [`G_unit_lengths`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L16) |
| theorem | [`G_count`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L18) |
| theorem | [`G_add`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L20) |
| theorem | [`G_parity`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L23) |
| theorem | [`parity_unique`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L31) |
| theorem | [`sum_collision`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L38) |
| def | [`scalarRead`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L42) |
| theorem | [`scalar_read_not_injective`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L45) |
| theorem | [`additive_read_coordinates`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L61) |
| theorem | [`additive_read_not_injective`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L71) |
| def | [`G_A`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L82) |
| theorem | [`G_first_activation`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L85) |
| theorem | [`G_reversible_classification`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L88) |
| theorem | [`G_renewal_unique`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L130) |
| theorem | [`G_generator_unique`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L137) |
| def | [`step`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L149) |
| theorem | [`step_bijective`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L151) |
| theorem | [`step_renewal`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L154) |
| theorem | [`unique_admissible`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L159) |
| theorem | [`injective_not_surjective_example`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L168) |
| theorem | [`additive_update_coordinates`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L187) |
| theorem | [`additive_update_unique`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L209) |
| def | [`Gupdate`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L228) |
| theorem | [`G_word_step`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L232) |
| theorem | [`word_to_step`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L238) |
| def | [`det2`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L243) |
| def | [`lin`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L245) |
| theorem | [`orientation_transport`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L248) |
| def | [`phase`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L254) |
| theorem | [`phase_explicit`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L256) |
| theorem | [`phase_transport`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L261) |
| theorem | [`antiform_unique`](https://github.com/ligocky82-wq/TASA-matematika/blob/76d627902f03db0653e445940d44583d2f14e961/TASA/GenesisRoot.lean#L270) |

## Reproduction

```sh
git checkout 76d627902f03db0653e445940d44583d2f14e961
lake exe cache get
lake build
```

The previous failed development attempts are retained in the branch history. The final successful source revision, not those intermediate revisions, is certified here. No new release or tag is created by this document.
