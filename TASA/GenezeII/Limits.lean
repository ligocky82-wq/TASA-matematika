import TASA.GenezeII.Polarization
import Mathlib

/-! G.19 completion: explicit uniform tail estimates and limits.
The separation of the two integer norm classes remains exact at
every tick; convergence is in the ratio coordinate only. -/
namespace TASA.GenezeII.Limits
open TASA.GenezeII.Phase
open TASA.GenezeII.Polarization
open Filter
open scoped Topology

theorem reciprocal_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 1/(n:ℝ) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (1/ε))
  have hN1 : (1:ℝ) < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN0R : (0:ℝ) < (N:ℝ) := by linarith only [hN1]
  have hN0 : 0 < N := by exact_mod_cast hN0R
  refine ⟨N,hN0,?_⟩
  intro n hn
  have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 1/ε < (n:ℝ) := lt_of_lt_of_le
    (lt_of_le_of_lt (le_max_right _ _) hN) hnR
  have hnr : 0 < (n:ℝ) := lt_of_lt_of_le hN0R hnR
  apply (div_lt_iff₀ hnr).2
  have h := (div_lt_iff₀ hε).1 ht
  simpa only [mul_comm] using h

theorem gap_le_reciprocal (n : ℕ) (hn : 0 < n) :
    (gap n:ℝ) ≤ 1/(n:ℝ) := by
  have hb : (gap n:ℝ) ≤ 1/((n:ℝ)*((n:ℝ)+1)) := by
    exact_mod_cast gap_upper_bound n hn
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hden : (n:ℝ) ≤ (n:ℝ)*((n:ℝ)+1) := by
    nlinarith only [sq_nonneg (n:ℝ)]
  exact le_trans hb (one_div_le_one_div_of_le hnR hden)

theorem gap_tendsto_zero :
    Tendsto (fun n : ℕ => (gap n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN,hsmall⟩ := reciprocal_small ε hε
  refine ⟨N,?_⟩
  intro n hn
  have hn0 := lt_of_lt_of_le hN hn
  have hp : (0:ℝ) < (gap n:ℝ) := by exact_mod_cast gap_positive n hn0
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  exact lt_of_le_of_lt (gap_le_reciprocal n hn0) (hsmall n hn)

theorem ratio_real_positive (n : ℕ) (hn : 0 < n) : (0:ℝ) < (ratio n:ℝ) := by
  have hp : (0:ℚ) < (p n:ℚ) := by exact_mod_cast (positive_state n).1
  have hq : (0:ℚ) < (q n:ℚ) := by exact_mod_cast denominator_positive n hn
  have h : (0:ℚ) < ratio n := div_pos hp hq
  exact_mod_cast h

theorem squared_error_real (n : ℕ) (hn : 0 < n) :
    |(ratio n:ℝ)^2-2| = 1/(q n:ℝ)^2 := by
  have hq : (0:ℝ) < (q n:ℝ) := by exact_mod_cast denominator_positive n hn
  have h : (ratio n:ℝ)^2-2=(-1:ℝ)^n/(q n:ℝ)^2 := by
    exact_mod_cast ratio_squared_defect n hn
  rw [h,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (pow_pos hq 2)]

theorem ratio_error_bound (n : ℕ) (hn : 0 < n) :
    |(ratio n:ℝ)-Real.sqrt 2| ≤ 1/(n:ℝ) := by
  have hr := ratio_real_positive n hn
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs1 : (1:ℝ) ≤ Real.sqrt 2 := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hsum : 1 ≤ (ratio n:ℝ)+Real.sqrt 2 := by linarith only [hs1,hr]
  have hfactor :
      |(ratio n:ℝ)-Real.sqrt 2|*((ratio n:ℝ)+Real.sqrt 2) = 1/(q n:ℝ)^2 := by
    calc
      _ = |((ratio n:ℝ)-Real.sqrt 2)*((ratio n:ℝ)+Real.sqrt 2)| := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (ratio n:ℝ)+Real.sqrt 2 by linarith only [hsum])]
      _ = |(ratio n:ℝ)^2-2| := by
        congr 1
        nlinarith only [hs]
      _ = _ := squared_error_real n hn
  have hle := mul_le_mul_of_nonneg_left hsum (abs_nonneg ((ratio n:ℝ)-Real.sqrt 2))
  rw [mul_one,hfactor] at hle
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hqn : (n:ℝ) ≤ (q n:ℝ) := by exact_mod_cast denominator_bound n
  have hq1 : (1:ℝ) ≤ (q n:ℝ) := le_trans hn1 hqn
  have hden : (n:ℝ) ≤ (q n:ℝ)^2 := by
    calc
      _ ≤ (q n:ℝ) := hqn
      _ = (q n:ℝ)*1 := (mul_one _).symm
      _ ≤ (q n:ℝ)*(q n:ℝ) := mul_le_mul_of_nonneg_left hq1 (by linarith only [hq1])
      _ = _ := (pow_two _).symm
  exact le_trans hle (one_div_le_one_div_of_le hnR hden)

theorem ratio_tendsto_sqrt_two :
    Tendsto (fun n : ℕ => (ratio n:ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN,hsmall⟩ := reciprocal_small ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (ratio_error_bound n (lt_of_lt_of_le hN hn)) (hsmall n hn)

theorem norm_separation_persists (n m : ℕ) :
    norm (2*n)-norm (2*m+1)=2 := by
  rw [norm_even,norm_odd]
  norm_num

end TASA.GenezeII.Limits

#print axioms TASA.GenezeII.Limits.reciprocal_small
#print axioms TASA.GenezeII.Limits.gap_le_reciprocal
#print axioms TASA.GenezeII.Limits.gap_tendsto_zero
#print axioms TASA.GenezeII.Limits.ratio_real_positive
#print axioms TASA.GenezeII.Limits.squared_error_real
#print axioms TASA.GenezeII.Limits.ratio_error_bound
#print axioms TASA.GenezeII.Limits.ratio_tendsto_sqrt_two
#print axioms TASA.GenezeII.Limits.norm_separation_persists
