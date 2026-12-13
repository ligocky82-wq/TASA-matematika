import TASAAppendixX.PeriodicTransfer

namespace TASAAppendixX
open scoped BigOperators

-- A removed branch is a dilation of the previous raster.
noncomputable def historySeries (j : ℕ) : PowerSeries ℤ :=
  dilate (zoomPrime j) (rasterSeries (zoomLevel j).val)

noncomputable def historyAnalytic (j : ℕ) (z : ℂ) : ℂ :=
  analyticRaster (zoomLevel j).val (z^(zoomPrime j))

theorem X14_formal_history (J : ℕ) :
    rasterSeries 1 = rasterSeries (zoomLevel J).val +
      ∑ j ∈ Finset.range J, historySeries j := by
  induction J with
  | zero => simp [zoomLevel]
  | succ J ih =>
    rw [X9_zoom_mul,Finset.sum_range_succ]
    have hs := X14_formal_split (zoomLevel J).val (zoomPrime J)
      (X9_zoom_prime J) (X9_next_coprime _ _)
    rw [hs]
    unfold historySeries at *
    calc
      rasterSeries 1 = rasterSeries (zoomLevel J).val +
          ∑ j ∈ Finset.range J, dilate (zoomPrime j) (rasterSeries (zoomLevel j).val) := ih
      _ = _ := by abel

theorem X14_analytic_history (J : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    analyticRaster 1 z = analyticRaster (zoomLevel J).val z +
      ∑ j ∈ Finset.range J, historyAnalytic j z := by
  induction J with
  | zero => simp [zoomLevel]
  | succ J ih =>
    rw [X9_zoom_mul,Finset.sum_range_succ]
    have hs := X14_analytic_split_disk (zoomLevel J).val (zoomPrime J)
      (X9_zoom_prime J) (X9_next_coprime _ _) z hz
    rw [hs]
    unfold historyAnalytic at *
    calc
      analyticRaster 1 z = analyticRaster (zoomLevel J).val z +
          ∑ j ∈ Finset.range J, analyticRaster (zoomLevel j).val (z^(zoomPrime j)) := ih
      _ = _ := by abel

-- The first nonzero coefficient identifies the prime removed at that step.
theorem X14_branch_first_zero (j n : ℕ) (hn : n < zoomPrime j) :
    decodeWord (historySeries j) n=0 := by
  rw [historySeries,dilate_coeff]
  by_cases hz : n=0
  · subst n
    rw [if_pos (dvd_zero _),Nat.zero_div,rasterSeries,X13_inverse]
    simp [positiveWord]
  · have hd : ¬zoomPrime j ∣ n := by
      intro hd
      exact (not_le_of_gt hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
    rw [if_neg hd]

theorem X14_branch_first_one (j : ℕ) :
    decodeWord (historySeries j) (zoomPrime j)=1 := by
  rw [historySeries,dilate_coeff,if_pos (dvd_refl _),
    Nat.div_self (X9_zoom_prime j).pos,rasterSeries,X13_inverse]
  simp [positiveWord,occupancy]

-- A fixed positive address is ultimately excluded except for the root 1.
theorem X14_word_stabilizes (n J : ℕ) (hn : n ≤ J) :
    positiveWord (zoomLevel J).val n = if n=1 then 1 else 0 := by
  by_cases h0 : n=0
  · subst n
    simp [positiveWord]
  · by_cases h1 : n=1
    · subst n
      simp [positiveWord,occupancy]
    · have hp := Nat.minFac_prime h1
      have hle := Nat.minFac_le (Nat.pos_of_ne_zero h0)
      have hlt : n.minFac < zoomPrime J := by
        have hh := X9_zoom_lower J
        omega
      have hd : n.minFac ∣ (zoomLevel J).val :=
        X9_no_skip _ _ _ hp hlt
      have hc : ¬ Nat.Coprime (zoomLevel J).val n :=
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hp,hd,Nat.minFac_dvd n⟩
      simp [positiveWord,occupancy,h0,h1,hc]

theorem X14_coeff_stabilizes (n J : ℕ) (hn : n ≤ J) :
    decodeWord (rasterSeries (zoomLevel J).val) n =
      decodeWord (PowerSeries.X : PowerSeries ℤ) n := by
  rw [rasterSeries,X13_inverse,X14_word_stabilizes n J hn]
  change (if n=1 then (1:ℤ) else 0)=PowerSeries.coeff ℤ n PowerSeries.X
  rw [PowerSeries.coeff_X]

-- The count and residual generating functions are exact formal identities.
def countSeries (M : ℕ) : PowerSeries ℤ :=
  encodeWord (fun n => (countNodes M n : ℤ))

def addressSeries : PowerSeries ℤ := encodeWord (fun n => (n : ℤ))

def residualSeries (M : ℕ) : PowerSeries ℤ := encodeWord (residual M)

theorem X14_count_generating (M : ℕ) :
    countSeries M*(1-(PowerSeries.X : PowerSeries ℤ))=rasterSeries M := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub]
  have hx := PowerSeries.coeff_mul_X_pow' (R := ℤ) (countSeries M) 1 n
  rw [pow_one] at hx
  rw [hx]
  simp only [countSeries,rasterSeries,encodeWord,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [countNodes,positiveWord]
  | succ n =>
    simp [countNodes,positiveWord]
    
theorem X14_address_generating :
    addressSeries*(1-(PowerSeries.X : PowerSeries ℤ))^2=PowerSeries.X := by
  have h : addressSeries*(1-(PowerSeries.X : PowerSeries ℤ))=rasterSeries 1 := by
    apply PowerSeries.ext
    intro n
    rw [mul_sub,mul_one,map_sub]
    have hx := PowerSeries.coeff_mul_X_pow' (R := ℤ) addressSeries 1 n
    rw [pow_one] at hx
    rw [hx]
    simp only [addressSeries,rasterSeries,encodeWord,PowerSeries.coeff_mk]
    cases n with
    | zero => simp [positiveWord]
    | succ n => simp [positiveWord,occupancy]
  rw [pow_two,← mul_assoc,h]
  have hn := X13_numerator 1 (by decide)
  rw [pow_one] at hn
  rw [hn]
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,numerator,PowerSeries.coeff_trunc]
  simp only [rasterSeries,encodeWord,PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_X]
  by_cases hn : n=1
  · subst n
    norm_num [positiveWord,occupancy]
  · by_cases h0 : n=0
    · subst n
      simp [positiveWord]
    · simp [hn,show ¬n<1+1 by omega]

theorem X14_residual_generating (M : ℕ) :
    residualSeries M =
      PowerSeries.C ℤ (M : ℤ)*countSeries M -
      PowerSeries.C ℤ (M.totient : ℤ)*addressSeries := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,mul_comm (PowerSeries.C ℤ (M : ℤ)),
    mul_comm (PowerSeries.C ℤ (M.totient : ℤ)),PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C]
  simp only [residualSeries,countSeries,addressSeries,encodeWord,PowerSeries.coeff_mk]
  unfold residual
  ring

#print axioms X14_formal_history
#print axioms X14_analytic_history
#print axioms X14_branch_first_zero
#print axioms X14_branch_first_one
#print axioms X14_coeff_stabilizes
#print axioms X14_count_generating
#print axioms X14_address_generating
#print axioms X14_residual_generating

end TASAAppendixX
