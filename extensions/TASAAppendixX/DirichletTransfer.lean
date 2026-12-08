import TASAAppendixX.AnalyticHistory
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TASAAppendixX
open scoped BigOperators

-- A Dirichlet realization of the same binary word, with address zero removed.
def dirichletWord (M n : ℕ) : ℂ := (occupancy M n : ℂ)

noncomputable def dirichletRaster (M : ℕ) (s : ℂ) : ℂ :=
  LSeries (dirichletWord M) s

theorem dirichletSummable (M : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (dirichletWord M) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n _
  unfold dirichletWord occupancy
  split_ifs <;> norm_num

-- Dilation of addresses produces multiplication by p^(-s).
noncomputable def dirichletBranchTerm (M p : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  if p∣n then LSeries.term (dirichletWord M) s (n/p)*(p : ℂ)^(-s) else 0

theorem dirichletBranch_hasSum (M p : ℕ) (hp : 0 < p) (s : ℂ) (hs : 1 < s.re) :
    HasSum (dirichletBranchTerm M p s) (dirichletRaster M s*(p : ℂ)^(-s)) := by
  have hi : Function.Injective (fun n : ℕ => p*n) := by
    intro a b h
    change p*a=p*b at h
    exact Nat.eq_of_mul_eq_mul_left hp h
  have ho : ∀ n ∉ Set.range (fun k : ℕ => p*k), dirichletBranchTerm M p s n=0 := by
    intro n hn
    unfold dirichletBranchTerm
    apply if_neg
    rintro ⟨k,rfl⟩
    exact hn ⟨k,rfl⟩
  apply (hi.hasSum_iff ho).mp
  have hh := (dirichletSummable M s hs).LSeriesHasSum
  change HasSum (LSeries.term (dirichletWord M) s) (dirichletRaster M s) at hh
  have he : (fun k : ℕ => dirichletBranchTerm M p s (p*k)) =
      (fun k : ℕ => LSeries.term (dirichletWord M) s k*(p : ℂ)^(-s)) := by
    funext k
    unfold dirichletBranchTerm
    rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp]
  change HasSum (fun k : ℕ => dirichletBranchTerm M p s (p*k)) _
  rw [he]
  exact hh.mul_right _

theorem dirichletTerm_split (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p)
    (s : ℂ) (n : ℕ) :
    LSeries.term (dirichletWord (M*p)) s n =
      LSeries.term (dirichletWord M) s n-dirichletBranchTerm M p s n := by
  by_cases hn : n=0
  · subst n
    simp [dirichletBranchTerm]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    by_cases hd : p∣n
    · obtain ⟨k,rfl⟩ := hd
      have hk : k≠0 := by intro h; apply hn; simp [h]
      have hco : Nat.Coprime M (p*k) ↔ Nat.Coprime M k := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨And.right,fun h => ⟨hc,h⟩⟩
      have hzero : ¬ Nat.Coprime (M*p) (p*k) := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp h).2)
          (dvd_mul_right p k)
      unfold dirichletBranchTerm
      rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp.pos,
        LSeries.term_of_ne_zero hk]
      have hpow : ((p*k : ℕ) : ℂ)^s=(p : ℂ)^s*(k : ℂ)^s := by
        rw [Nat.cast_mul]
        simpa only [Complex.ofReal_natCast] using
          Complex.mul_cpow_ofReal_nonneg (a := (p : ℝ)) (b := (k : ℝ))
            (by positivity) (by positivity) s
      rw [hpow,Complex.cpow_neg]
      unfold dirichletWord occupancy
      rw [if_neg hzero]
      simp only [hco]
      push_cast
      simp only [zero_div,div_eq_mul_inv,mul_inv_rev]
      ring
    · unfold dirichletBranchTerm
      rw [if_neg hd,sub_zero]
      have he : occupancy (M*p) n=occupancy M n := by
        have h := X7_split_conservation M p n hp hc
        simpa [removedBranch,hd] using h
      rw [dirichletWord,dirichletWord,he]

set_option maxHeartbeats 800000 in
theorem X_dirichlet_zoom (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p)
    (s : ℂ) (hs : 1 < s.re) :
    dirichletRaster (M*p) s=dirichletRaster M s*(1-(p : ℂ)^(-s)) := by
  have hA : HasSum (LSeries.term (dirichletWord M) s) (dirichletRaster M s) :=
    (dirichletSummable M s hs).LSeriesHasSum
  have hB := dirichletBranch_hasSum M p hp.pos s hs
  have h : HasSum
      (fun n : ℕ => LSeries.term (dirichletWord M) s n-dirichletBranchTerm M p s n)
      (dirichletRaster M s-dirichletRaster M s*(p : ℂ)^(-s)) := hA.sub hB
  have he : (fun n : ℕ => LSeries.term (dirichletWord M) s n-dirichletBranchTerm M p s n)=
      LSeries.term (dirichletWord (M*p)) s := by
    funext n
    exact (dirichletTerm_split M p hp hc s n).symm
  rw [he] at h
  have hC : HasSum (LSeries.term (dirichletWord (M*p)) s) (dirichletRaster (M*p) s) :=
    (dirichletSummable (M*p) s hs).LSeriesHasSum
  rw [hC.unique h]
  ring

theorem X_dirichlet_root (s : ℂ) (hs : 1 < s.re) :
    dirichletRaster 1 s=riemannZeta s := by
  have h : dirichletWord 1=1 := by
    funext n
    simp [dirichletWord,occupancy]
  unfold dirichletRaster
  rw [h,LSeries_one_eq_riemannZeta hs]

-- Finite product derived from the native zoom enumeration.
noncomputable def finiteEulerFactor (J : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range J, (1-(zoomPrime j : ℂ)^(-s))

theorem X_dirichlet_finite_product (J : ℕ) (s : ℂ) (hs : 1 < s.re) :
    dirichletRaster (zoomLevel J).val s=riemannZeta s*finiteEulerFactor J s := by
  induction J with
  | zero => simpa [zoomLevel,finiteEulerFactor] using X_dirichlet_root s hs
  | succ J ih =>
    rw [X9_zoom_mul,X_dirichlet_zoom _ _ (X9_zoom_prime J)
      (X9_next_coprime _ _) s hs,ih]
    unfold finiteEulerFactor
    rw [Finset.prod_range_succ]
    ring

-- Finite factors are nonzero throughout the positive half-plane.
theorem X_euler_factor_nonzero (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    1-(p : ℂ)^(-s)≠0 := by
  have hnorm : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  intro h
  have he : (p : ℂ)^(-s)=1 := by linear_combination -h
  rw [he,norm_one] at hnorm
  exact lt_irrefl _ hnorm

theorem X_finite_euler_nonzero (J : ℕ) (s : ℂ) (hs : 0 < s.re) :
    finiteEulerFactor J s≠0 := by
  unfold finiteEulerFactor
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => X_euler_factor_nonzero _ (X9_zoom_prime j) s hs)

-- The continuation candidate is the zeta function times the finite factor.
-- Equality to the Dirichlet series is certified only in its convergence domain.
noncomputable def continuedRaster (J : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s*finiteEulerFactor J s

theorem X_dirichlet_extension_agrees (J : ℕ) (s : ℂ) (hs : 1 < s.re) :
    continuedRaster J s=dirichletRaster (zoomLevel J).val s :=
  (X_dirichlet_finite_product J s hs).symm

theorem X_dirichlet_zero_equiv (J : ℕ) (s : ℂ) (hs : 0 < s.re) :
    continuedRaster J s=0 ↔ riemannZeta s=0 := by
  unfold continuedRaster
  rw [mul_eq_zero]
  simp [X_finite_euler_nonzero J s hs]

-- The prime support, rather than prime multiplicity, controls occupancy.
def primeSupportProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem primeSupportProduct_pos_support (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < primeSupportProduct S ∧ (primeSupportProduct S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [primeSupportProduct]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ S, Nat.Prime q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hsupp⟩ := ih hsub
    have he : primeSupportProduct (insert p S) = p*primeSupportProduct S := by
      simp [primeSupportProduct,Finset.prod_insert hpS]
    rw [he]
    refine ⟨Nat.mul_pos hp.pos hpos,?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,hsupp]
    ext q
    simp

theorem coprime_of_equal_support (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (h : M.primeFactors=N.primeFactors) (a : ℕ) :
    Nat.Coprime M a ↔ Nat.Coprime N a := by
  constructor
  · intro hm
    by_contra hn
    obtain ⟨p,hp,hpn,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem : p ∈ N.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hN.ne').mpr ⟨hp,hpn⟩
    rw [← h] at hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mem_primeFactors hmem,hpa⟩) hm
  · intro hn
    by_contra hm
    obtain ⟨p,hp,hpm,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hmem : p ∈ M.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hp,hpm⟩
    rw [h] at hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mem_primeFactors hmem,hpa⟩) hn

theorem X_dirichlet_support_invariant (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (h : M.primeFactors=N.primeFactors) :
    dirichletWord M=dirichletWord N := by
  funext a
  unfold dirichletWord occupancy
  simp only [coprime_of_equal_support M N hM hN h a]

noncomputable def supportEulerFactor (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1-(p : ℂ)^(-s))

theorem X_dirichlet_support_product (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (s : ℂ) (hs : 1 < s.re) :
    dirichletRaster (primeSupportProduct S) s =
      riemannZeta s*supportEulerFactor S s := by
  induction S using Finset.induction_on with
  | empty => simpa [primeSupportProduct,supportEulerFactor] using X_dirichlet_root s hs
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ S, Nat.Prime q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hsupp⟩ := primeSupportProduct_pos_support S hsub
    have hnd : ¬ p ∣ primeSupportProduct S := by
      intro hd
      have hh := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,hd⟩
      rw [hsupp] at hh
      exact hpS hh
    have hc : Nat.Coprime (primeSupportProduct S) p :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm
    have he : primeSupportProduct (insert p S) = primeSupportProduct S*p := by
      simp [primeSupportProduct,Finset.prod_insert hpS,mul_comm]
    rw [he,X_dirichlet_zoom _ p hp hc s hs,ih hsub]
    unfold supportEulerFactor
    rw [Finset.prod_insert hpS]
    ring

-- Arbitrary positive modulus, including all nonsquarefree cases.
theorem X_dirichlet_arbitrary_modulus (M : ℕ) (hM : 0 < M)
    (s : ℂ) (hs : 1 < s.re) :
    dirichletRaster M s=riemannZeta s*supportEulerFactor M.primeFactors s := by
  have hp : ∀ p ∈ M.primeFactors, p.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨hpos,hsupp⟩ := primeSupportProduct_pos_support M.primeFactors hp
  have he := X_dirichlet_support_invariant M (primeSupportProduct M.primeFactors)
    hM hpos hsupp.symm
  calc
    dirichletRaster M s = dirichletRaster (primeSupportProduct M.primeFactors) s := by
      unfold dirichletRaster
      rw [he]
    _ = _ := X_dirichlet_support_product M.primeFactors hp s hs

theorem X_support_euler_nonzero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (s : ℂ) (hs : 0 < s.re) :
    supportEulerFactor S s≠0 := by
  unfold supportEulerFactor
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => X_euler_factor_nonzero p (hS p hp) s hs)

-- Every finite Euler factor is entire; prove differentiability directly.
theorem eulerFactor_differentiable (p : ℕ) (hp : p.Prime) (s : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ => 1-(p : ℂ)^(-t)) s := by
  have hp0 : (p : ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have hn : DifferentiableAt ℂ (fun t : ℂ => -t) s :=
    differentiableAt_id.neg
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) s :=
    differentiableAt_const (1 : ℂ)
  exact hconst.sub (hn.const_cpow (Or.inl hp0))

theorem supportEuler_differentiable (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (s : ℂ) :
    DifferentiableAt ℂ (supportEulerFactor S) s := by
  unfold supportEulerFactor
  exact DifferentiableAt.finset_prod (fun p hp => eulerFactor_differentiable p (hS p hp) s)

noncomputable def continuedModulus (M : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s*supportEulerFactor M.primeFactors s

theorem X_modulus_extension_agrees (M : ℕ) (hM : 0 < M) (s : ℂ) (hs : 1 < s.re) :
    continuedModulus M s=dirichletRaster M s :=
  (X_dirichlet_arbitrary_modulus M hM s hs).symm

theorem X_modulus_holomorphic (M : ℕ) :
    AnalyticOnNhd ℂ (continuedModulus M) ({1} : Set ℂ)ᶜ := by
  have hd : DifferentiableOn ℂ (continuedModulus M) ({1} : Set ℂ)ᶜ := by
    intro s hs
    have hne : s≠1 := by simpa using hs
    exact ((differentiableAt_riemannZeta hne).mul
      (supportEuler_differentiable M.primeFactors
        (fun _ hp => Nat.prime_of_mem_primeFactors hp) s)).differentiableWithinAt
  exact hd.analyticOnNhd isClosed_singleton.isOpen_compl

theorem X_modulus_zero_equiv (M : ℕ) (s : ℂ) (hs : 0 < s.re) :
    continuedModulus M s=0 ↔ riemannZeta s=0 := by
  unfold continuedModulus
  rw [mul_eq_zero]
  simp [X_support_euler_nonzero M.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) s hs]

theorem X_generated_holomorphic (J : ℕ) :
    AnalyticOnNhd ℂ (continuedRaster J) ({1} : Set ℂ)ᶜ := by
  have hd : DifferentiableOn ℂ (continuedRaster J) ({1} : Set ℂ)ᶜ := by
    intro s hs
    have hne : s≠1 := by simpa using hs
    have hf : DifferentiableAt ℂ (finiteEulerFactor J) s := by
      unfold finiteEulerFactor
      exact DifferentiableAt.finset_prod
        (fun j _ => eulerFactor_differentiable _ (X9_zoom_prime j) s)
    exact ((differentiableAt_riemannZeta hne).mul hf).differentiableWithinAt
  exact hd.analyticOnNhd isClosed_singleton.isOpen_compl

#print axioms X_dirichlet_support_invariant
#print axioms X_dirichlet_arbitrary_modulus
#print axioms X_modulus_extension_agrees
#print axioms X_modulus_holomorphic
#print axioms X_modulus_zero_equiv
#print axioms X_generated_holomorphic

#print axioms X_dirichlet_zoom
#print axioms X_dirichlet_finite_product
#print axioms X_finite_euler_nonzero
#print axioms X_dirichlet_extension_agrees
#print axioms X_dirichlet_zero_equiv

end TASAAppendixX
