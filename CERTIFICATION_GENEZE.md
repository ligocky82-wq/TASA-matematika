# Certificate — Geneze aritmetického programu (G.1–G.7)

Author: Marek Ligocký  
Verification date: 2026-12-13  
Certified mathematical revision: [7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504](https://github.com/ligocky82-wq/TASA-matematika/commit/7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504)  
Baseline: [v1.3.1](https://github.com/ligocky82-wq/TASA-matematika/releases/tag/v1.3.1), TASA 6.3 and Appendices X–Z.  
Lean 4.19.0 / Mathlib v4.19.0; dependency revisions pinned.

## Verification

| Workflow | Result |
|---|---|
| [Standard build](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175966) | success |
| [Clean project reproduction](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175962) | success |
| [Dedicated G.1–G.7 audit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/49120175994) | success |

The dedicated log contains 17 successful dependency reports, with the union of dependencies exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx` or project-specific axioms were reported. The source checks and strict build passed. The clean-build checksum manifest is preserved in [SOURCE-GENEZE-SHA256.txt](SOURCE-GENEZE-SHA256.txt). It covers the root project and pinned configuration, not the separate historical X extension.

## New source inventory

- One module: [TASA/GenezeDual.lean](https://github.com/ligocky82-wq/TASA-matematika/blob/7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504/TASA/GenezeDual.lean), imported by TASA.lean.
- 51 theorem declarations and 15 definitions (source counts, including helpers).
- 692 newline-terminated source lines, 693 split-line entries including the final empty line.
- Git blob: `4bd9b2dff2f76f397a7a3129fd6d7ffb1653d780`.
- SHA-256: `431c0894819521a39ef81e3b6b32b518e31b9f38b550ed2aaf8e43b8328c74e1`.
- Complete tree inventory: 50 Lean files including the separate historical Appendix X extension.

## Certified mathematical statements

| Block | Formal content and principal declarations |
|---|---|
| G.1 | Exact density is injective on finite sets of primes; native chain realizes product address and capacity; generator is recovered from branch ratio. `density_injective`, `chainSet_address`, `chainSet_cap`, `generator_from_branches`. |
| G.2 | Dirichlet convolution inverse on the native support, normalized branch sum and difference, inverse coefficient and finite residual. `nativeAF_moebius_inverse`, `normalized_native_branches`, `difference_inverse`, `difference_residual`. |
| G.3 | Nonvanishing of both branch multipliers in the open strip; invariance of the zero set for arbitrary finite choices; the actual one-step retained and removed L-series agree with their multipliers in the absolute-convergence half-plane. `all_branch_zeros`, `branch_choices_card`, `actual_removed_image`, `actual_retained_image`. |
| G.4 | Exact paired integer residue with opposite phase terms and sum equal to the scaled parent residue. `removed_residue_law`, `paired_residue`. |
| G.5 | Native coefficients eventually agree with the unit at each fixed address; every finite generated analytic image retains the same strip zero set and the tail at each such zero equals −1. `coefficients_eventually_unit`, `chain_zeros`, `persistent_spectral_tail`, `spectral_limit_obstruction`. |
| G.6 | Corrected product-pair predicate classifies primes for every address, with no bound on the address; below the cubic threshold admissible factor pairs have prime components; product depth has an exact lower bound. `native_pair_read`, `corrected_pair_exact`, `cubic_pair_factors_prime`, `depth_lower`. |
| G.7 | Full Pell tick preserves unit norm with cancelling increments; the branch phase terms cancel exactly. `pell_signature`, `phase_signature`. The notation 1,0,1 summarizes these two identities; it is not a new recurrence or an identification of the locations of analytic and geometric zeros. |

The theorem statements govern the precise scope. The product-pair criterion is exact and makes no complexity claim. The zero-set audit establishes equality of sets, not a new theorem on the locations or multiplicities of all zeta zeros. See [declaration index](THEOREM-INDEX-GENEZE.md).

## Reproduce

```sh
git clone https://github.com/ligocky82-wq/TASA-matematika.git
cd TASA-matematika
git checkout 7c6c4ee664ac742f400eedfa6e81d4f3d6fc4504
lake exe cache get
rm -rf .lake/build
lake build TASA
lake env lean -DwarningAsError=true TASA/GenezeDual.lean
```

The previous releases and their certificates are retained. The separate Appendix X source and its locked configuration are unchanged from v1.3.1.
