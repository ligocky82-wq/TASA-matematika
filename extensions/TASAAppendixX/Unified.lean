import TASA.Genesis
import TASAAppendixX.WordClosure
import TASAAppendixX.MainTheorem
import TASAAppendixX.AnalyticLimit
import TASAAppendixX.AlgebraicClosure

namespace TASAAppendixX
open TASA
open scoped BigOperators

-- Named propositions keep the integrated certificate inspectable by layer.
def GenesisLaw : Prop :=
  (∀ U V : GWord, (((Gupdate U V).1.length : ℤ),((Gupdate U V).2.length : ℤ)) =
    T ((U.length : ℤ),(V.length : ℤ))) ∧
  (∃! c : ℤ, Function.Bijective (G_A c) ∧
    ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1) ∧
  (∀ x y : ℤ, x*(T (x,y)).2-y*(T (x,y)).1=Q (x,y)) ∧
  (∀ n : ℕ, Q (orbit n)=(-1 : ℤ)^n) ∧
  Function.Injective orbit ∧
  (∀ n : ℕ, orbit (2*n)=pellPair n) ∧
  (∀ a b c d : ℤ, a*d-b*c = -1 →
    ((∀ v : ℤ × ℤ, form a b c d v = 0 → v=(0,0)) ↔ a+d≠0)) ∧
  (∀ n : ℕ, MPH_x n^2-2*MPH_y n^2=1) ∧
  (∀ n k : ℕ, 0 < n → (halfTick (MPH_N n)^k=1 ↔ 2*n ∣ k)) ∧
  (∀ a b : ℕ, 0 < a → (MPH_N a ∣ MPH_N b ↔ a ∣ b)) ∧
  (∀ a b : ℕ, Nat.gcd (MPH_N a) (MPH_N b)=MPH_N (Nat.gcd a b))

theorem unified_generator : ∃! c : ℤ, Function.Bijective (G_A c) ∧
    ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1 := by
  refine ⟨2, ⟨(G_reversible_classification 2).mpr (Or.inr rfl), ?_⟩, ?_⟩
  · exact ⟨(0,1), by decide⟩
  · intro c hc
    exact G_generator_unique c hc.1 hc.2

theorem unified_genesis : GenesisLaw :=
  ⟨G_word_to_T, unified_generator, G_det_form, orbit_invariant,
    G_time_injective, G_full_tick, X1_classification, MPH_norm,
    X2_return_iff, X3_dvd_iff, GC_N_gcd⟩

def PhaseLaw : Prop :=
  (∀ n : ℕ, ∀ [NeZero n] [NeZero (2*n)],
    Nonempty (Multiplicative (ZMod n) ≃* G n) ∧
    Nonempty (Multiplicative (ZMod (2*n)) ≃* H n)) ∧
  Nonempty ((ZMod 6 ⧸ K20_phaseHom.ker) ≃+ ZMod 3) ∧
  (∀ n : ℕ, 0 < n →
    orderOf (halfTick (MPH_N n))=2*n ∧ orderOf (MPH_modP (MPH_N n))=n) ∧
  (∀ n k : ℕ, halfTick (MPH_N n)^(2*k)=MPH_modP (MPH_N n)^k) ∧
  (∀ n d : ℕ, ∀ h : d∣n, Function.Surjective (rho n d h)) ∧
  (∀ n d c : ℕ, ∀ hd : d∣n, ∀ hc : c∣d, ∀ u : G n,
    rho d c hc (rho n d hd u)=rho n c (dvd_trans hc hd) u) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → ∀ r : Fin a, ∀ s : Fin b,
    r.val ≡ s.val [MOD Nat.gcd a b] →
    ∃! k : Fin (Nat.lcm a b), k.val % a=r.val ∧ k.val % b=s.val) ∧
  (∀ k : ZMod 6, matrixReduction 5 (MPH_N 6) (by decide)
    (MPH_modP (MPH_N 6)^k.val)=K20_matrixPower k) ∧
  (∀ k : ZMod 6, areaMod 5 (pOrbit 5 k.val)=
    (if K20_reduce k=0 then 0 else if K20_reduce k=1 then 2 else 3))

theorem unified_phase : PhaseLaw :=
  ⟨fun n _ _ => ⟨⟨Psi n⟩,⟨Theta n⟩⟩, ⟨K20_quotientIso⟩,
    X2_order, X4_even_embedding, X5_surjective, X5_comp,
    X6_address_CRT, X5_phase_bridge, X5_phase_readout⟩

def ArithmeticLaw : Prop :=
  (∀ M a : ℕ, 0 < M → (Nat.gcd (MPH_N a) (MPH_N M)=2 ↔ Nat.Coprime M a)) ∧
  (∀ n : ℕ, 2 ≤ n → (n.Prime ↔ ∀ d : ℕ, 2 ≤ d → MPH_N d ∣ MPH_N n → d=n)) ∧
  (∀ M : ℕ, ∀ hM : 0 < M, (nextAddress M hM).Prime) ∧
  StrictMono zoomPrime ∧
  (∀ q : ℕ, q.Prime → ∃ k : ℕ, zoomPrime k=q) ∧
  (∀ J a : ℕ, occupancy (zoomLevel J).val a+
    ∑ j ∈ Finset.range J, removedBranch (zoomLevel j).val (zoomPrime j) a=1) ∧
  (∀ a : ℕ, 2 ≤ a → ∃ k : ℕ, zoomPrime k=a.minFac ∧
    removedBranch (zoomLevel k).val (zoomPrime k) a=1 ∧
    ∀ j < k, removedBranch (zoomLevel j).val (zoomPrime j) a=0)

theorem unified_arithmetic : ArithmeticLaw :=
  ⟨pell_survives_iff, X8_prime_return, X9_next_prime, X9_zoom_strict,
    X9_all_primes, X9_history_partition, X9_first_removed_branch⟩

def ResidualLaw : Prop :=
  (∀ M X : ℕ, countNodes M X=(X/M)*M.totient+countNodes M (X%M)) ∧
  (∀ M X : ℕ, residual M X=residual M (X%M)) ∧
  (∀ M X : ℕ, 0 < M →
    (residual M (X+1)-residual M X+(M.totient : ℤ))/(M : ℤ)=
      (occupancy M (X+1) : ℤ)) ∧
  (∀ M p X : ℕ, p.Prime → Nat.Coprime M p →
    countNodes (M*p) X+countNodes M (X/p)=countNodes M X) ∧
  (∀ M p X : ℕ, p.Prime → Nat.Coprime M p →
    residual (M*p) X=(p : ℤ)*(residual M X-residual M (X/p))+
      (M.totient : ℤ)*((X%p : ℕ) : ℤ)) ∧
  (∀ J X : ℕ, countNodes (zoomLevel J).val X+
    ∑ j ∈ Finset.range J, branchCount j X=X) ∧
  (∀ h X : ℕ, 1 ≤ h → h ≤ X → X < (h+1)^2 →
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (lcmHorizon h)*(X : ℚ)+phaseError (lcmHorizon h) X)

theorem unified_residual : ResidualLaw :=
  ⟨X10_count, X10_residual_mod, X10_residual_inverse,
    X11_count_conservation, X11_residual_zoom, X11_history_count, X12_lcm_count⟩

def AnalyticLaw : Prop :=
  (∀ w : ℕ → ℤ, decodeWord (encodeWord w)=w) ∧
  (∀ M d : ℕ, 0 < M → (WordPeriod M d ↔ radicalModulus M ∣ d)) ∧
  (∀ M : ℕ, 0 < M → rasterSeries M*(1-(PowerSeries.X : PowerSeries ℤ)^M)=
    (numerator M : PowerSeries ℤ)) ∧
  (∀ M N : ℕ, (∀ᶠ z in nhds (0 : ℂ), analyticRaster M z=analyticRaster N z) →
    positiveWord M=positiveWord N) ∧
  (∀ M p : ℕ, p.Prime → Nat.Coprime M p →
    rasterSeries (M*p)=rasterSeries M-dilate p (rasterSeries M)) ∧
  (∀ M p : ℕ, p.Prime → Nat.Coprime M p →
    recoverSeries p (rasterSeries (M*p))=rasterSeries M) ∧
  (∀ M p : ℕ, p.Prime → Nat.Coprime M p → ∀ z : ℂ, ‖z‖ < 1 →
    analyticRaster (M*p) z=analyticRaster M z-analyticRaster M (z^p)) ∧
  (∀ z : ℂ, ‖z‖ < 1 → Filter.Tendsto
    (fun J : ℕ => analyticRaster (zoomLevel J).val z) Filter.atTop (nhds z)) ∧
  (∀ M h X : ℕ, 1 ≤ h → h ≤ X → X < (h+1)^2 → Horizon M h →
    primePrefixPolynomial X=PowerSeries.trunc (X+1) (rasterSeries M)-Polynomial.X+
      PowerSeries.trunc (X+1) (encodeWord (primePrefixWord h)))

theorem unified_analytic : AnalyticLaw :=
  ⟨X13_inverse, X13_period_iff, X13_numerator, X13_analytic_faithful,
    X14_formal_split, X14_raster_inverse, X14_analytic_split_disk,
    X14_analytic_limit, X14_prime_prefix⟩

def ObservationLaw : Prop :=
  (∀ L : ℕ, 0 < L → ∃ p c : ℕ, p.Prime ∧ ¬c.Prime ∧ p ≡ c [MOD L]) ∧
  (∀ m L : ℕ, MPH_modP m ^ L=1 →
    MPH_modP m ^ 2=MPH_modP m ^ (2*(L+1))) ∧
  (∀ xs : List (ℤ × ℤ), ∀ m : ℕ, xs.length+1 ≤ m →
    (∀ v ∈ xs, v.2≠0) → (∀ v ∈ xs, ‖(v.1 : ℂ)/(v.2 : ℂ)‖ < 1) →
    ∃ w : ℕ → ℤ, weightedWord m w ≠ (fun _ => 0) ∧
      (∀ n : ℕ, 0 < n → weightedWord m w (m+n)=weightedWord m w n) ∧
      (∀ v ∈ xs, weightedAnalytic m w ((v.1 : ℂ)/(v.2 : ℂ))=0))

theorem unified_observation : ObservationLaw :=
  ⟨X15_collision, X15_matrix_collision, X16_fixed_period_collision⟩

def DirichletLaw : Prop :=
  (∀ M : ℕ, 0 < M → ∀ s : ℂ, 1 < s.re →
    dirichletRaster M s=riemannZeta s*supportEulerFactor M.primeFactors s) ∧
  (∀ M : ℕ, 0 < M → ∀ s : ℂ, 1 < s.re →
    continuedModulus M s=dirichletRaster M s) ∧
  (∀ M : ℕ, AnalyticOnNhd ℂ (continuedModulus M) ({1} : Set ℂ)ᶜ) ∧
  (∀ M : ℕ, ∀ s : ℂ, 0 < s.re →
    (continuedModulus M s=0 ↔ riemannZeta s=0))

theorem unified_dirichlet : DirichletLaw :=
  ⟨X_dirichlet_arbitrary_modulus, X_modulus_extension_agrees,
    X_modulus_holomorphic, X_modulus_zero_equiv⟩

-- The certificate is a conjunction of mathematical laws, not a list of imports.
theorem X_unified :
    GenesisLaw ∧ PhaseLaw ∧ ArithmeticLaw ∧ ResidualLaw ∧
    AnalyticLaw ∧ ObservationLaw ∧ DirichletLaw :=
  ⟨unified_genesis, unified_phase, unified_arithmetic, unified_residual,
    unified_analytic, unified_observation, unified_dirichlet⟩

#print axioms unified_generator
#print axioms unified_genesis
#print axioms unified_phase
#print axioms unified_arithmetic
#print axioms unified_residual
#print axioms unified_analytic
#print axioms unified_observation
#print axioms unified_dirichlet
#print axioms X_unified

end TASAAppendixX
