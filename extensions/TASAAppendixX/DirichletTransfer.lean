import TASAAppendixX.AnalyticHistory
import Mathlib.NumberTheory.LSeries.Dirichlet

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

#print axioms X_dirichlet_zoom
#print axioms X_dirichlet_finite_product
#print axioms X_finite_euler_nonzero
#print axioms X_dirichlet_extension_agrees
#print axioms X_dirichlet_zero_equiv

end TASAAppendixX
