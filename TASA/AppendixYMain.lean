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
  have hsum : Y_count m m = Y_count m r +
      (∑ a ∈ Finset.range (m-r), Y_bit (r+a+1) m) := by
    calc
      Y_count m m = Y_count m (r+(m-r)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  rw [hsum]
  have hb : (∑ a ∈ Finset.range (m-r), Y_bit (r+a+1) m) ≤ ((m-r : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ a ∈ Finset.range (m-r), (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => (Y_bit_bounds (r+a+1) m).2
      _ = _ := by simp
  omega

attribute [-instance] Int.instNormedCommRing in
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

theorem Y_bit_shift (a m : ℕ) (ha : 0 < a) :
    Y_bit (a+m) m = Y_bit a m := by
  rw [Y_bit_native (a+m) m (by omega), Y_bit_native a m ha]
  simp only [Nat.gcd_add_self_left]

theorem Y_count_period (m x : ℕ) :
    Y_count m (m+x) = Y_count m m + Y_count m x := by
  unfold Y_count
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show m+a+1 = a+1+m by omega, Y_bit_shift (a+1) m (by omega)]

theorem Y_res_period_native (m x : ℕ) :
    Y_res (m : ℤ) (Y_count m m) ((m+x : ℕ) : ℤ) (Y_count m (m+x)) =
      Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x) := by
  rw [Y_count_period, Nat.cast_add]
  unfold Y_res
  ring

theorem Y_global_bound (m x : ℕ) (hm : 0 < m) :
    |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ m
    · exact Y_prefix_bound m x hx
    · have he : m+(x-m) = x := by omega
      have hp := Y_res_period_native m (x-m)
      rw [he] at hp
      rw [hp]
      exact ih (x-m) (by omega)

def Y_horizonCount (h X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, Y_horizonBit h (a+1)

def Y_primeCount (X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, if Nat.Prime (a+1) then 1 else 0

theorem Y_count_primes (h X : ℕ) (hh : X < (h+1)^2) :
    Y_horizonCount h X = Y_primeCount X := by
  unfold Y_horizonCount Y_primeCount
  apply Finset.sum_congr rfl
  intro a ha
  have ht := Finset.mem_range.mp ha
  exact Y_horizonBit_correct (a+1) h (by omega)

-- Unconditional reconstruction and global bounds; no analytic hypothesis.
theorem Y_main (h X : ℕ) (hh : X < (h+1)^2) :
    (∀ a : ℕ, a ≤ X → Y_horizonBit h a = if Nat.Prime a then 1 else 0) ∧
    (Y_horizonCount h X = Y_primeCount X) ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) := by
  refine ⟨?_, Y_count_primes h X hh, Y_global_bound⟩
  intro a ha
  exact Y_horizonBit_correct a h (lt_of_le_of_lt ha hh)

theorem Y_main_all (X : ℕ) :
    (∀ a : ℕ, a ≤ X → Y_horizonBit (Nat.sqrt X) a = if Nat.Prime a then 1 else 0) ∧
    (Y_horizonCount (Nat.sqrt X) X = Y_primeCount X) ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) :=
  Y_main (Nat.sqrt X) X (Nat.lt_succ_sqrt' X)

#print axioms Y_main_all
#print axioms Y_main
#print axioms Y_prime_test
#print axioms Y_prefix_bound

end TASA.AppendixY
