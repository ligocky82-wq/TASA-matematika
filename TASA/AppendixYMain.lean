import TASA.AppendixY

open scoped BigOperators

namespace TASA.AppendixY

-- Classification from the frozen Pell closing modules alone.
theorem Y_factorial_test (a h : ℕ) (ha : 1 < a) :
    Nat.gcd (MPH_N a) (MPH_N h.factorial) = 2 ↔ h < a.minFac := by
  rw [Y_coprime a h.factorial (by omega)]
  change Nat.Coprime a h.factorial ↔ _
  exact Nat.coprime_factorial_iff (by omega)

theorem Y_prime_test (a : ℕ) (ha : 1 < a) :
    Nat.gcd (MPH_N a) (MPH_N (a-1).factorial) = 2 ↔ Nat.Prime a := by
  rw [Y_factorial_test a (a-1) ha]
  constructor
  · intro h
    by_contra hn
    have hl := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ a)).mp hn
    omega
  · intro hp
    rw [hp.minFac_eq]
    omega

-- The finite horizon can use a common closing module.
theorem Y_horizon_test (a h : ℕ) (ha : 1 < a)
    (hh : a < (h+1)^2) :
    Nat.gcd (MPH_N a) (MPH_N h.factorial) = 2 ↔
      Nat.Prime a ∧ h < a := by
  rw [Y_factorial_test a h ha]
  constructor
  · intro ht
    have hp : Nat.Prime a := by
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < a) hn
      have hm : (h+1)^2 ≤ a.minFac^2 := by
        simpa [pow_two] using Nat.mul_le_mul (by omega : h+1 ≤ a.minFac)
          (by omega : h+1 ≤ a.minFac)
      omega
    exact ⟨hp, by simpa [hp.minFac_eq] using ht⟩
  · rintro ⟨hp, ht⟩
    simpa [hp.minFac_eq] using ht

def Y_primeBit (a : ℕ) : ℤ :=
  if 1 < a then Y_bit a (a-1).factorial else 0

theorem Y_primeBit_correct (a : ℕ) :
    Y_primeBit a = if Nat.Prime a then 1 else 0 := by
  by_cases ha : 1 < a
  · simp only [Y_primeBit, if_pos ha, Y_bit, Y_prime_test a ha]
  · have hn : ¬ Nat.Prime a := fun hp => ha hp.one_lt
    simp [Y_primeBit, ha, hn]

def Y_horizonBit (h a : ℕ) : ℤ :=
  if a ≤ h then Y_primeBit a else if 1 < a then Y_bit a h.factorial else 0

theorem Y_horizonBit_correct (a h : ℕ) (hh : a < (h+1)^2) :
    Y_horizonBit h a = if Nat.Prime a then 1 else 0 := by
  by_cases hl : a ≤ h
  · simp [Y_horizonBit, hl, Y_primeBit_correct]
  · by_cases ha : 1 < a
    · simp [Y_horizonBit, hl, ha, Y_bit, Y_horizon_test a h ha hh,
        show h < a by omega]
    · have hn : ¬ Nat.Prime a := fun hp => ha hp.one_lt
      simp [Y_horizonBit, hl, ha, hn]

-- Finite prefix counts are not assumed as hypotheses.
def Y_count (m x : ℕ) : ℤ :=
  ∑ a ∈ Finset.range x, Y_bit (a+1) m

theorem Y_bit_bounds (a m : ℕ) : 0 ≤ Y_bit a m ∧ Y_bit a m ≤ 1 := by
  unfold Y_bit
  split <;> omega

theorem Y_count_bounds (m x : ℕ) : 0 ≤ Y_count m x ∧ Y_count m x ≤ (x : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun a _ => (Y_bit_bounds (a+1) m).1
  · calc
      Y_count m x ≤ ∑ a ∈ Finset.range x, (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => (Y_bit_bounds (a+1) m).2
      _ = (x : ℤ) := by simp

theorem Y_count_mono (m x y : ℕ) (h : x ≤ y) :
    Y_count m x ≤ Y_count m y := by
  unfold Y_count
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro a _ _
    exact (Y_bit_bounds (a+1) m).1

theorem Y_count_diff_bound (m r : ℕ) (hr : r ≤ m) :
    Y_count m m - Y_count m r ≤ (m : ℤ) - r := by
  have he : r+(m-r)=m := by omega
  unfold Y_count
  rw [← he, Finset.sum_range_add]
  have hb : (∑ a ∈ Finset.range (m-r), Y_bit (r+a+1) m) ≤ ((m-r : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ a ∈ Finset.range (m-r), (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => (Y_bit_bounds (r+a+1) m).2
      _ = _ := by simp
  omega

theorem Y_prefix_bound (m r : ℕ) (hr : r ≤ m) :
    |Y_res (m : ℤ) (Y_count m m) (r : ℤ) (Y_count m r)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) := by
  apply Y_cap_bound
  · exact (Y_count_bounds m m).1
  · exact (Y_count_bounds m m).2
  · exact (Y_count_bounds m r).1
  · exact Y_count_mono m r m hr
  · exact (Y_count_bounds m r).2
  · have hd := Y_count_diff_bound m r hr
    linarith

-- The conjunction records the precise unconditional constructive result.
theorem Y_main (h X : ℕ) (hh : X < (h+1)^2) :
    (∀ a : ℕ, a ≤ X → Y_horizonBit h a = if Nat.Prime a then 1 else 0) ∧
    (∀ m r : ℕ, r ≤ m →
      |Y_res (m : ℤ) (Y_count m m) (r : ℤ) (Y_count m r)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) := by
  refine ⟨?_, Y_prefix_bound⟩
  intro a ha
  exact Y_horizonBit_correct a h (lt_of_le_of_lt ha hh)

#print axioms Y_main
#print axioms Y_prime_test
#print axioms Y_prefix_bound

end TASA.AppendixY
