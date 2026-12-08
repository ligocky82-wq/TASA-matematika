import TASAAppendixX.AnalyticHistory
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace TASAAppendixX
open scoped BigOperators

-- Dilation commutes with the shift by a full period.
theorem dilate_sub (p : ℕ) (F G : PowerSeries ℤ) :
    dilate p (F-G)=dilate p F-dilate p G := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (F-G)) n=PowerSeries.coeff ℤ n (dilate p F-dilate p G)
  rw [map_sub]
  change decodeWord (dilate p (F-G)) n=decodeWord (dilate p F) n-decodeWord (dilate p G) n
  rw [dilate_coeff,dilate_coeff,dilate_coeff]
  split_ifs with h
  · exact map_sub (PowerSeries.coeff ℤ (n/p)) F G
  · simp

theorem dilate_shift (p M : ℕ) (hp : 0 < p) (F : PowerSeries ℤ) :
    dilate p (F*PowerSeries.X^M)=dilate p F*PowerSeries.X^(M*p) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (F*PowerSeries.X^M)) n=PowerSeries.coeff ℤ n _
  rw [dilate_coeff,PowerSeries.coeff_mul_X_pow']
  change (if p∣n then decodeWord (F*PowerSeries.X^M) (n/p) else 0)=
    if M*p≤n then decodeWord (dilate p F) (n-M*p) else 0
  by_cases hd : p∣n
  · obtain ⟨k,rfl⟩ := hd
    have hh : M*p≤p*k ↔ M≤k := by
      rw [Nat.mul_comm M p]
      exact ⟨fun h => Nat.le_of_mul_le_mul_left h hp,fun h => Nat.mul_le_mul_left p h⟩
    rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp]
    change PowerSeries.coeff ℤ k (F*PowerSeries.X^M)=_
    rw [PowerSeries.coeff_mul_X_pow']
    by_cases hk : M≤k
    · rw [if_pos hk,if_pos (hh.mpr hk)]
      have he : p*k-M*p=p*(k-M) := by rw [Nat.mul_comm M p,Nat.mul_sub]
      rw [he,dilate_coeff,if_pos (dvd_mul_right p (k-M)),Nat.mul_div_cancel_left _ hp]
      rfl
    · rw [if_neg hk,if_neg (fun h => hk (hh.mp h))]
  · rw [if_neg hd]
    by_cases h : M*p≤n
    · have hnot : ¬p∣n-M*p := fun hdiv => hd ((Nat.dvd_sub_iff_left h (dvd_mul_left p M)).mp hdiv)
      rw [if_pos h,dilate_coeff,if_neg hnot]
    · rw [if_neg h]

theorem dilate_polynomial (p : ℕ) (hp : 0 < p) (B : Polynomial ℤ) :
    dilate p (B : PowerSeries ℤ)=((Polynomial.expand ℤ p B : Polynomial ℤ) : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (B : PowerSeries ℤ)) n=_
  rw [dilate_coeff,Polynomial.coeff_coe,Polynomial.coeff_expand hp]
  simp only [decodeWord,Polynomial.coeff_coe]

noncomputable def zoomPolynomial (M p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range p, Polynomial.X^(M*k)

theorem zoomPolynomial_factor (M p : ℕ) :
    (zoomPolynomial M p : PowerSeries ℤ)*(1-PowerSeries.X^M)=
      1-PowerSeries.X^(M*p) := by
  unfold zoomPolynomial
  change Polynomial.coeToPowerSeries.ringHom
      (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial ℤ)^(M*k)) * _=_
  rw [map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_pow,Polynomial.coe_X,pow_mul]
  exact geom_sum_mul_neg ((PowerSeries.X : PowerSeries ℤ)^M) p

-- The finite numerator evolves by multiplication and polynomial expansion only.
theorem X14_polynomial_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    numerator (M*p)=numerator M*zoomPolynomial M p-Polynomial.expand ℤ p (numerator M) := by
  have ha := X13_numerator M hM
  have hb := X13_numerator (M*p) (Nat.mul_pos hM hp.pos)
  have hd := congrArg (dilate p) ha
  rw [mul_sub,mul_one,dilate_sub,dilate_shift p M hp.pos,dilate_polynomial p hp.pos] at hd
  have hd' : dilate p (rasterSeries M)*(1-PowerSeries.X^(M*p))=
      ((Polynomial.expand ℤ p (numerator M) : Polynomial ℤ) : PowerSeries ℤ) := by
    rwa [mul_sub,mul_one]
  have hg := zoomPolynomial_factor M p
  apply Polynomial.coe_injective (R := ℤ)
  change (numerator (M*p) : PowerSeries ℤ) =
    ((numerator M*zoomPolynomial M p-Polynomial.expand ℤ p (numerator M) : Polynomial ℤ) : PowerSeries ℤ)
  rw [Polynomial.coe_sub,Polynomial.coe_mul,← hb,← ha,← hd',
    X14_formal_split M p hp hc]
  calc
    (rasterSeries M-dilate p (rasterSeries M))*(1-PowerSeries.X^(M*p)) =
      rasterSeries M*(1-PowerSeries.X^(M*p))-
        dilate p (rasterSeries M)*(1-PowerSeries.X^(M*p)) := by ring
    _ = _ := by rw [← hg]; ring

-- Uniform geometric majorant on each closed disk of radius r<1.
theorem positiveWord_binary (M n : ℕ) :
    positiveWord M n=0 ∨ positiveWord M n=1 := by
  unfold positiveWord occupancy
  split_ifs <;> simp

theorem X14_limit_bound (J : ℕ) (_hJ : 1 ≤ J) (z : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hz : ‖z‖ ≤ r) :
    ‖analyticRaster (zoomLevel J).val z-z‖ ≤ r^J*(1-r)⁻¹ := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr1
  let f : ℕ → ℂ := fun n => (positiveWord (zoomLevel J).val n : ℂ)*z^n -
    if n=1 then z else 0
  have hs : HasSum f (analyticRaster (zoomLevel J).val z-z) := by
    have hh : HasSum (fun n : ℕ => if n=1 then z else 0) z :=
      hasSum_ite_eq 1 z
    exact (X13_hasSum_word _ z ((unitDisk_iff z).mpr hz1)).sub hh
  have hzero : ∀ n < J, f n=0 := by
    intro n hn
    dsimp [f]
    rw [X14_word_stabilizes n J hn.le]
    by_cases h : n=1
    · subst n
      simp
    · simp [h]
  have hsum : (∑ n ∈ Finset.range J, f n)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact hzero n (Finset.mem_range.mp hn)
  have ht : HasSum (fun n : ℕ => f (n+J)) (analyticRaster (zoomLevel J).val z-z) := by
    apply (hasSum_nat_add_iff J).mpr
    rwa [hsum,add_zero]
  have hg : HasSum (fun n : ℕ => r^J*r^n) (r^J*(1-r)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr])).mul_left _
  apply ht.norm_le_of_bounded hg
  intro n
  by_cases h : n+J=1
  · have hh : f (n+J)=0 := by
      rw [h]
      simp [f,positiveWord,occupancy]
    rw [hh,norm_zero]
    positivity
  · dsimp [f]
    rw [if_neg h,sub_zero,norm_mul,norm_pow]
    rcases positiveWord_binary (zoomLevel J).val (n+J) with he|he
    · rw [he]
      simp
      positivity
    · rw [he]
      simp only [Int.cast_one,norm_one,one_mul]
      rw [← pow_add,add_comm J n]
      exact pow_le_pow_left₀ (norm_nonneg _) hz _
      
theorem X14_analytic_limit (z : ℂ) (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun J : ℕ => analyticRaster (zoomLevel J).val z)
      Filter.atTop (nhds z) := by
  have hb : ∀ᶠ J : ℕ in Filter.atTop,
      ‖analyticRaster (zoomLevel J).val z-z‖ ≤ ‖z‖^J*(1-‖z‖)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with J hJ
    exact X14_limit_bound J hJ z ‖z‖ (norm_nonneg _) hz le_rfl
  have ht : Filter.Tendsto (fun J : ℕ => ‖z‖^J*(1-‖z‖)⁻¹) Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖‖z‖‖ < 1 by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz)
    simpa only [zero_mul] using hp.mul_const ((1-‖z‖)⁻¹)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall (fun J => norm_nonneg _)) hb ht

theorem X14_history_limit (z : ℂ) (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, historyAnalytic j z)
      Filter.atTop (nhds (analyticRaster 1 z-z)) := by
  have he : (fun J : ℕ => ∑ j ∈ Finset.range J, historyAnalytic j z)=
      fun J => analyticRaster 1 z-analyticRaster (zoomLevel J).val z := by
    funext J
    have hh := X14_analytic_history J z hz
    linear_combination -hh
  rw [he]
  exact tendsto_const_nhds.sub (X14_analytic_limit z hz)

#print axioms X14_polynomial_zoom
#print axioms X14_limit_bound
#print axioms X14_analytic_limit
#print axioms X14_history_limit

end TASAAppendixX
