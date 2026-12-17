import TASA.AppendixYSpectrum

open scoped BigOperators

namespace TASA.AppendixY.Reference

-- Actual full periods, not independent capacity parameters.
def capacity (m : ℕ) : ℤ := Y_count m m

def residue (m X : ℕ) : ℤ :=
  Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X)

attribute [-instance] Int.instNormedCommRing in
theorem count_blocks (m k : ℕ) :
    Y_count m (m*k) = (k : ℤ)*capacity m := by
  induction k with
  | zero => simp [Y_count]
  | succ k ih =>
    rw [show m*(k+1)=m+m*k by ring, Y_count_period, ih]
    simp only [Nat.cast_succ, capacity]
    ring

-- X.10 (32), derived from X.11 (37) and the periodic count.
theorem capacity_zoom (m p : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    capacity (m*p) = ((p : ℤ)-1)*capacity m := by
  unfold capacity
  rw [Zoom.count_split m p (m*p) hp hc, Nat.mul_div_cancel m hp.pos,
    count_blocks]
  unfold capacity
  ring

-- X.11 (39) over the actual count and capacity definitions.
attribute [-instance] Int.instNormedCommRing in
theorem residue_zoom (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    residue (m*p) X =
      (p : ℤ)*(residue m X-residue m (X/p)) +
      capacity m * ((X%p : ℕ) : ℤ) := by
  have hx : (X : ℤ) = (p : ℤ)*((X/p : ℕ) : ℤ) + ((X%p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod X p).symm
  unfold residue
  rw [capacity_zoom m p hp hc, Zoom.count_split m p X hp hc, Nat.cast_mul]
  have h := Y_res_step (m : ℤ) (capacity m) (p : ℤ) (X : ℤ)
    ((X/p : ℕ) : ℤ) ((X%p : ℕ) : ℤ) (Y_count m X)
    (Y_count m (X/p)) hx
  linarith only [h, show (p : ℤ) * (Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X) -
    Y_res (m : ℤ) (capacity m) ((X/p : ℕ) : ℤ) (Y_count m (X/p))) =
    (p : ℤ)*Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X) -
    (p : ℤ)*Y_res (m : ℤ) (capacity m) ((X/p : ℕ) : ℤ) (Y_count m (X/p)) by ring]

-- An exact interval relation with no real division.
theorem interval_balance (m A B : ℕ) :
    (m : ℤ)*(Y_count m B-Y_count m A) =
      capacity m*((B : ℤ)-(A : ℤ)) + residue m B-residue m A := by
  unfold residue Y_res
  ring

theorem residue_recover_bit (m X : ℕ) :
    residue m (X+1)-residue m X+capacity m =
      (m : ℤ)*Y_bit (X+1) m := by
  unfold residue
  rw [Zoom.count_succ m X, Nat.cast_add, Nat.cast_one]
  exact Y_res_decode (m : ℤ) (capacity m) (X : ℤ)
    (Y_count m X) (Y_bit (X+1) m)

theorem residue_bound (m X : ℕ) (hm : 0 < m) :
    |residue m X| ≤ capacity m*((m : ℤ)-capacity m) :=
  Y_global_bound m X hm

-- Prefix differences are bounded by the number of newly exposed addresses.
theorem prefix_difference (m a b : ℕ) (hab : a ≤ b) :
    Y_count m b-Y_count m a ≤ (b : ℤ)-(a : ℤ) := by
  have he : a+(b-a)=b := by omega
  have hs : Y_count m b = Y_count m a +
      ∑ i ∈ Finset.range (b-a), Y_bit (a+i+1) m := by
    calc
      Y_count m b = Y_count m (a+(b-a)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  have hb : (∑ i ∈ Finset.range (b-a), Y_bit (a+i+1) m) ≤ ((b-a : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (b-a), (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => (Y_bit_bounds (a+i+1) m).2
      _ = _ := by simp
  rw [Nat.cast_sub hab] at hb
  linarith only [hs,hb]

theorem next_coprime (m : ℕ) (hm : 0 < m) :
    Nat.Coprime (BridgeX.nextGenerator m hm) m := by
  have h := BridgeX.X9_next_spec m hm
  exact (BridgeX.X3_coprime _ _ (by have := h.1; omega)).mp h.2

theorem earlier_excluded (m : ℕ) (hm : 0 < m) (a : ℕ)
    (ha : 1 < a) (hlt : a < BridgeX.nextGenerator m hm) :
    ¬ Nat.Coprime a m := by
  intro hc
  have hv : BridgeX.admissible m a :=
    ⟨ha,(BridgeX.X3_coprime a m (by omega)).mpr hc⟩
  have hb := BridgeX.X9_next_min m hm a hv
  omega

theorem bit_one (m : ℕ) : Y_bit 1 m = 1 := by
  simp [Y_bit_native 1 m (by decide)]

theorem bit_of_coprime (a m : ℕ) (ha : 0 < a) (h : Nat.Coprime a m) :
    Y_bit a m = 1 := by
  rw [Y_bit_native a m ha]
  exact if_pos h

theorem bit_of_not_coprime (a m : ℕ) (ha : 0 < a) (h : ¬ Nat.Coprime a m) :
    Y_bit a m = 0 := by
  rw [Y_bit_native a m ha]
  exact if_neg h

theorem before_generator_count (m : ℕ) (hm : 0 < m) (x : ℕ)
    (hx : 0 < x) (hlt : x < BridgeX.nextGenerator m hm) :
    Y_count m x = 1 := by
  induction x with
  | zero => omega
  | succ n ih =>
    rw [Zoom.count_succ]
    by_cases hz : n = 0
    · subst n
      simp [Y_count, bit_one]
    · have hprev := ih (by omega) (by omega)
      have hbit := bit_of_not_coprime (n+1) m (by omega)
        (earlier_excluded m hm (n+1) (by omega) hlt)
      rw [hprev,hbit]
      ring

theorem at_generator_count (m : ℕ) (hm : 0 < m) :
    Y_count m (BridgeX.nextGenerator m hm) = 2 := by
  let p := BridgeX.nextGenerator m hm
  have hp : 1 < p := (BridgeX.X9_next_spec m hm).1
  have hprev := before_generator_count m hm (p-1) (by omega) (by omega)
  have he : p-1+1=p := by omega
  have hs := Zoom.count_succ m (p-1)
  rw [he,hprev,bit_of_coprime p m (by omega) (next_coprime m hm)] at hs
  exact hs

-- Once the new prime is retained in the found-prime ledger, the correction
-- is bounded by the previous layer's prefix beyond that prime.
theorem next_corrected_bound (m : ℕ) (hm : 0 < m) (X : ℕ)
    (hX : BridgeX.nextGenerator m hm * BridgeX.nextGenerator m hm ≤ X) :
    let p := BridgeX.nextGenerator m hm
    0 ≤ Y_count m X - Y_count (m*p) X - 1 ∧
      Y_count m X - Y_count (m*p) X - 1 ≤ ((X/p : ℕ) : ℤ)-(p : ℤ)+1 := by
  let p := BridgeX.nextGenerator m hm
  change 0 ≤ Y_count m X - Y_count (m*p) X - 1 ∧
    Y_count m X - Y_count (m*p) X - 1 ≤ ((X/p : ℕ) : ℤ)-(p : ℤ)+1
  have hp := BridgeX.X9_next_prime m hm
  have hc := next_coprime m hm
  have hq : p ≤ X/p := (Nat.le_div_iff_mul_le hp.pos).mpr hX
  have hcount : Y_count m p = 2 := at_generator_count m hm
  have hlo := Y_count_mono m p (X/p) hq
  have hhi := prefix_difference m p (X/p) hq
  rw [Zoom.internal_reference m p X hp hc]
  constructor <;> linarith only [hcount,hlo,hhi]

-- X.8.5: exact cancellation when crossing the square of the next generator.
theorem square_boundary (m : ℕ) (hm : 0 < m) :
    let p := BridgeX.nextGenerator m hm
    Y_count (m*p) (p*p)+1 = Y_count m (p*p-1) := by
  let p := BridgeX.nextGenerator m hm
  change Y_count (m*p) (p*p)+1 = Y_count m (p*p-1)
  have hp : Nat.Prime p := BridgeX.X9_next_prime m hm
  have hc : Nat.Coprime p m := next_coprime m hm
  have hpp : 0 < p*p := Nat.mul_pos hp.pos hp.pos
  have hc2 : Nat.Coprime (p*p) m :=
    ((Zoom.coprime_product m p p).mpr ⟨hc.symm,hc.symm⟩).symm
  have hb := bit_of_coprime (p*p) m hpp hc2
  have he : p*p-1+1=p*p := by omega
  have hs := Zoom.count_succ m (p*p-1)
  rw [he,hb] at hs
  have hcount : Y_count m p = 2 := at_generator_count m hm
  rw [Zoom.count_split m p (p*p) hp hc, Nat.mul_div_cancel p hp.pos]
  linarith only [hs,hcount]

#print axioms capacity_zoom
#print axioms residue_zoom
#print axioms next_corrected_bound
#print axioms square_boundary

end TASA.AppendixY.Reference
