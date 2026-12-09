# Appendix X → Appendix Y: proof concordance

Author: Marek Ligocký

The published TASA 6.2 and Appendix X remain unchanged. The frozen Lean base is
`ff0ddc53bff7cebf2f52ab8b6836e6949e9a58b6` (v1.0.0).
This branch adds an explicit bridge; it does not replace the original proofs.
The identifiers X.1–X.16 below refer to theorem numbers, not section numbers.

## Dependency chain

`Core → Genesis → GenesisClosure → ClosureAudit → AppendixY → AppendixYMain → AppendixYConfrontation → AppendixYBridgeX`
(the arrows describe the proof dependencies, not all imports).

## Concordance

| Appendix X | Lean declaration or bridge | Coverage |
|---|---|---|
| X.1 (section X.2.3) | `pell_invariant`, `G_det_form`, `BridgeX.X_orientation` | Concrete T orientation; general GL2 anisotropy equivalence not yet bridged |
| X.2 (X.4.2) | `G_full_tick`, `G_tick_matrix`, `BridgeX.X_full_order` | Full-tick order; half-tick order 2n not yet bridged |
| X.3 (X.4.3) | `BridgeX.X3_dvd`, `X3_equal`, `X3_coprime`, `X3_gcd` | Both directions of divisibility and equality; shared closure |
| X.4 (X.5.1) | `BridgeX.X4_shift`, `MPH_exact_order` | Shift and order; explicit group isomorphisms not yet bridged |
| X.5 (X.5.2) | `GC_N_dvd`, `BridgeX.X3_dvd` | Divisibility basis; full fibre cardinality and reductions not yet bridged |
| X.6 (X.5.4) | `Y_product_card`, `GC_N_gcd` | Component facts; group fibre product not yet bridged |
| X.7 (X.6.2–4) | `Y_local_card`, `Y_product_card`, `BridgeX.X7_scale_det` | Local cardinality facts and determinant identity; full zoom occupancy recurrence not yet bridged |
| X.8 (X.7.1) | `MPH_exact_order`, `Y_prime_test` | Exact order and equivalent prime predicate; subgroup characterization not yet bridged |
| X.9 (X.7.2) | `BridgeX.X9_exists`, `X9_next_spec`, `X9_next_min`, `X9_next_least_missing_prime` | Next generator exists and is least missing prime; infinite enumeration not yet bridged |
| X.10 (X.8.1–2) | `BridgeX.X10_period`, `X10_bound`, `Y_res_decode`, `Y_density_collision` | Exact periodic count, residual bound and decoding; density update still needs its cardinality link |
| X.11 (X.8.3) | `BridgeX.X11_transport` | Algebraic residual transport with supplied counts; pointwise sieve and count recurrence still to be linked |
| X.12 (X.8.5) | `BridgeX.X12_root_exact`, `X12_root_count`, `Y_main_all` | Universal horizon classification and count via factorial common closure (equivalent support of primes); not literal primorial formula |
| X.13 (X.9.1) | `Y_count_period` | Periodic base; full formal power series isomorphism not yet bridged |
| X.14 (X.9.3) | `Y_res_step` | Related arithmetic identity; formal substitution/polynomial law not yet bridged |
| X.15 (X.10.1) | `Y_periodic_obstruction` | General no-go for any positive-period observation; application to finite matrix tuple still to be linked |
| X.16 (X.10.2) | `Y_point_collision` | Concrete two-point witness; arbitrary finite rational points not yet bridged |

## Exact new bridge

`rootN n` is defined from the original orbit at step 2n. `rootN_eq` identifies it with `MPH_N n`.
`nextGenerator` is the least address greater than one sharing closure 2 with the current register. The predicate does not use primality.
`rootHorizonBit` uses only the orbit-derived closure and the factorial horizon.
`X12_root_exact` and `X12_root_count` connect that actual definition to the standard primality indicator and count.

The determinant collision, periodic obstruction, density collision and zero-fibre algebra are already in the confrontation module.
The actual analytic identity for the Dirichlet series and its continued zero set must be linked separately.
The constructive specification concerns exact prime classification/count and period-dependent phase bounds, not the asymptotic error predicate of RH.

## Verification

New bridge declarations are certified only after the GitHub Lean and clean reproduction workflows succeed for the corresponding commit. This table is a dependency inventory, not a claim that every statement of X.1–X.16 is already formalized.

## Carrier extension (Y1)

`TASA/AppendixYCarrier.lean` imports the BridgeX module. Its declarations connect X.2.1 (adjacent determinant and rational addresses), X.4 (time recovery), and X.12 (root horizon output). The scalar time and state decoder obstructions use orbit indices 2 and 4. The linear scalar obstruction holds over any field, and the ratio obstruction is an explicit real-valued analogue of K24. The optional third coordinate is a zero-coordinate embedding with a left inverse and commuting update. These are obstructions to the specified projections and a sufficiency result for the integer pair carrier, not a contradiction in the real numbers or a general ban on scalar encodings. Verification is recorded per commit by CI.

## Zoom extension (Y2)

`TASA/AppendixYZoom.lean` supplies the pointwise split (28) of X.7.4 and the prefix recurrence (37) of X.8.3 directly over `Y_bit` and `Y_count`. The latter is proved by induction over the horizon, not assumed as an input. `internal_reference` and `internal_reference_bound` give the precise eliminated prefix and its integer bound. `history_split` telescopes the actual successive prefix states, assuming the prime and coprimality conditions that are supplied by the generator specification in BridgeX. The full capacity recurrence and direct connection of residue transport to that recurrence remain separate proof obligations. The period-dependent bound is not a uniform asymptotic error bound relative to Li.

## Spectrum extension (Y3)

`TASA/AppendixYSpectrum.lean` supplies a proof of nonvanishing of the actual complex multiplier `1 - p^(-s)` for real p > 1 and positive real part of s, zero-set invariance in the open critical strip, and an explicit decoder obstruction for two multiplier-related images of the native states M=30 and M=210. The coefficient split is taken from the Zoom module, not postulated. The specification covers sets of zero locations; multiplicities, summation of the Dirichlet series, and identification of the continued functions with those series remain analytic proof obligations. The analytic identity (58) and its continuation are established in the text of X.10.3; they are not yet formalized in this module. The witness concerns the family of filtered images, not two distinct zeta functions.

## Reference extension (Y4)

`TASA/AppendixYReference.lean` completes the connection between the actual prefix recurrence (37), capacity update (32), and integer residue transport (39) of X.8. The capacity and residue are defined from the real prefix counts of the Pell bits; they are not free input parameters. `capacity_zoom` is derived from the periodic prefix law and `Zoom.count_split`. `residue_zoom` instantiates the certified algebraic identity `Y_res_step` with that capacity and count update. `interval_balance` and `residue_recover_bit` give the integer forms of (40) and (34); `residue_bound` is (35).
The next-generator results use the actual `BridgeX.nextGenerator`, rather than presupposing a list of primes. Minimality proves that the prefix just before p contains only the unit, and the prefix at p contains two addresses. For X >= p^2, `next_corrected_bound` bounds the difference in counts after accounting for the retained generator p. `square_boundary` gives the exact cancellation at the next prime square as in X.8.5, uniformly over positive starting registers with their least missing prime. In the successive primorial construction this is precisely the preservation of the prime-count ledger at the boundary. All these statements are internal reference laws, not an estimate against an externally prescribed trend. Certification is determined by the workflow results for the committed source.

## Operations extension (Y5)

`TASA/AppendixYOperations.lean` introduces actual Mathlib formal power series over the integers and L-series over the complex numbers. It imports the certified Reference layer. Its construction follows X.9.1–X.9.5 and X.10.3, not an independent assumed model.

- `read_word`, `word_injective`: exact coefficient inverse (47).
- `finite_period_numerator`, `native_period_numerator`: identity (46) in the ring of formal power series, with coefficients of the numerator supported in 1..M.
- `formal_zoom`: coefficient realization of substitution and the split (50), directly from the native bit split (28).
- `formal_zoom_commutes`: equality of the resulting native series for either order of the two integer factors.
- `count_series_difference`: first difference recovers the occupancy series, the first identity (54).
- `weighted_horizon_readout`: rational finite weighted count, using an arbitrary supplied sequence of integer horizons; specializing to integer kth roots gives the prime-power count.
- `dirichlet_zoom`: actual L-series recurrence (58) for Re(s)>1, derived by a single-prime Dirichlet convolution and absolute summability, not an assumed analytic multiplier relation.

The zero-set obstruction of Spectrum concerns the continued multiplier images in the critical strip. Operations links the coefficient recurrence to actual convergent L-series in the half-plane of absolute convergence; identification of their continuations with a finite product times zeta and multiplicities of zeros are separate statements. This is an audit of exact arithmetical outputs and their representations, not an implication of the RH asymptotic error bound. Verification of new declarations is recorded per commit by CI.

### Explicit zeta-product link

The Operations extension now also contains `dirichlet_unit`, `product_image_eq`, `product_image_zero_set`, `actual_layers`, and `actual_layer_zero_collision`. The finite product image is defined recursively starting at riemannZeta and using the concrete Euler factors. Local admissibility consists of primality and coprimality with the product of the other generators. Thus the product of the factors is linked to the L-series of the actual Pell coefficients in Re(s)>1. The equality of zero locations for the explicit product extensions is a separate theorem on the critical strip. This establishes the concrete layer witness 30 vs 210, subject to successful CI for these new declarations. Holomorphic continuation and equality of zero multiplicities have not yet been formalized in Operations.

## Final extension (Y6)

`TASA/AppendixYFinal.lean` completes the planned module architecture. It defines a concrete sequence of positive moduli starting at 1 and choosing the next generator solely by the least native admissible Pell address. The proof of positivity uses the existing generator theorem. No input sequence of primes is supplied.

- `generator_prime`, `generator_missing`, `generator_least`, `generator_strict`, `generator_lower`: generator conditions and ordered growth.
- `prime_eventually_included`, `prime_divisor_origin`, `generator_complete`, `generator_unique`: completeness and uniqueness of the enumeration (X.9).
- `native_history`, `native_residue_transport`, `native_square_boundary`: exact history, residual transport and boundary compensation for the actual recursive sequence, with the local admissibility conditions discharged internally.
- `native_output_exact`, `native_count_exact`: exact finite horizon classification and count from the original orbit (X.12).
- `actual_zero_decoder_obstruction`: no single decoder on strip-zero locations alone can recover the addressed coefficient of every admissible filtered image; uses the concrete product extensions of the actual L-series for 30 and 210.
- `constructive_audit`: an explicit proposition collecting exact reconstruction, complete ordered genesis, native history, phase bound, boundary compensation, scalar/periodic/zero-set obstructions, coefficient inversion, and actual analytic image.

The root horizon algorithm uses the common factorial closure, while the actual prime-generation sequence uses primorial layers. The cutoff lemmas connect these two constructions directly: the generated modulus at the first next generator greater than h has exactly the prime support of h!, so their native bits agree. The theorem native_layer_count proves the literal counting formula (42) from the generated layer. No equality of running-time complexity is asserted. The final proposition proves sufficiency and the specified information losses. It does not assert RH or its negation, nor the uniform error estimate relative to Li. The mathematical status of every new declaration is determined by the CI result for the exact source commit.

The preceding Operations module contains 19 theorem declarations (not 20). The nine previously certified modules contain 131 theorem declarations; Final adds 29, yielding 160 when verified. The older intermediate source inventory is superseded by this actual count.

The seven cutoff declarations added after the initial Final module prove existence of a cutoff, its minimality, its exact prime support, equality of native coprimality tests, and the literal horizon count. The unified Audit now includes this layer count and the actual residue transport.
