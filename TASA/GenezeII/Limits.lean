import TASA.GenezeII.Polarization
import Mathlib

/-! G.19: exact discrete precision, without an additional limit object. -/
namespace TASA.GenezeII.Limits
open TASA.GenezeII.Phase
open TASA.GenezeII.Polarization

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_le_reciprocal (n : ℕ) (hn : 0 < n) :
    gap n ≤ 1/(n:ℚ) := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  have hden : (n:ℚ)≤(n:ℚ)*((n:ℚ)+1) := by
    nlinarith only [sq_nonneg (n:ℚ)]
  exact le_trans (gap_upper_bound n hn) (one_div_le_one_div_of_le hnQ hden)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_arbitrary_precision (M n : ℕ) (hM : 0 < M) (hn : M≤n) :
    0<gap n ∧ gap n<1/(M:ℚ) := by
  have hn0 := lt_of_lt_of_le hM hn
  have hMQ : (0:ℚ)<M := by exact_mod_cast hM
  have hnQ : (M:ℚ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℚ)≤n := by exact_mod_cast (show 1≤n by omega)
  have ht : (n:ℚ)<(n:ℚ)*((n:ℚ)+1) := by
    nlinarith only [hn1, sq_nonneg ((n:ℚ)-1)]
  exact ⟨gap_positive n hn0,lt_of_le_of_lt (gap_upper_bound n hn0)
    (one_div_lt_one_div_of_lt hMQ (lt_of_le_of_lt hnQ ht))⟩

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem squared_error_exact (n : ℕ) (hn : 0 < n) :
    |ratio n^2-2|=1/(q n:ℚ)^2 := by
  have hq : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  rw [ratio_squared_defect n hn,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (pow_pos hq 2)]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem squared_error_precision (M n : ℕ) (hM : 0 < M) (hn : M<n) :
    |ratio n^2-2|<1/(M:ℚ) := by
  have hn0 : 0<n := by omega
  have hMQ : (0:ℚ)<M := by exact_mod_cast hM
  have hnQ : (M:ℚ)<n := by exact_mod_cast hn
  have hq : (n:ℚ)≤q n := by exact_mod_cast denominator_bound n
  have hn1 : (1:ℚ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hq1 : (1:ℚ)≤q n := le_trans hn1 hq
  have hs : (q n:ℚ)≤(q n:ℚ)^2 := by
    nlinarith only [hq1,sq_nonneg ((q n:ℚ)-1)]
  rw [squared_error_exact n hn0]
  exact one_div_lt_one_div_of_lt hMQ (lt_of_lt_of_le hnQ (le_trans hq hs))

attribute [-instance] Int.instNormedCommRing in
theorem integer_gap_precision (M n : ℕ) (hM : 0<M) (hn : M≤n) :
    (M:ℤ)<q n*q (n+1) := by
  have hnZ : (M:ℤ)≤n := by exact_mod_cast hn
  have h0 := denominator_bound n
  have h1 := denominator_bound (n+1)
  push_cast at h1
  have hq0 : 0<q n := denominator_positive n (by omega)
  have hq2 : 2≤q (n+1) := by omega
  nlinarith only [hnZ,h0,hq0,hq2,
    mul_nonneg (show 0≤q n by omega) (show 0≤q (n+1)-2 by omega)]

attribute [-instance] Int.instNormedCommRing in
theorem integer_squared_precision (M n : ℕ) (_hM : 0<M) (hn : M<n) :
    (M:ℤ)<(q n)^2 := by
  have hnZ : (M:ℤ)<n := by exact_mod_cast hn
  have h0 := denominator_bound n
  have hq : 1≤q n := by omega
  nlinarith only [hnZ,h0,hq,sq_nonneg (q n-1)]

theorem norm_separation_persists (n m : ℕ) :
    norm (2*n)-norm (2*m+1)=2 := by
  rw [norm_even,norm_odd]
  norm_num

theorem discrete_precision (M n : ℕ) (hM : 0<M) (hn : M<n) :
    (M:ℤ)<q n*q (n+1) ∧ (M:ℤ)<(q n)^2 ∧
    |ratio n^2-2|<1/(M:ℚ) ∧ norm n≠0 :=
  ⟨integer_gap_precision M n hM (by omega),integer_squared_precision M n hM hn,
    squared_error_precision M n hM hn,norm_nonzero n⟩

end TASA.GenezeII.Limits

#print axioms TASA.GenezeII.Limits.gap_le_reciprocal
#print axioms TASA.GenezeII.Limits.gap_arbitrary_precision
#print axioms TASA.GenezeII.Limits.squared_error_exact
#print axioms TASA.GenezeII.Limits.squared_error_precision
#print axioms TASA.GenezeII.Limits.integer_gap_precision
#print axioms TASA.GenezeII.Limits.integer_squared_precision
#print axioms TASA.GenezeII.Limits.norm_separation_persists
#print axioms TASA.GenezeII.Limits.discrete_precision
