import TASA.AppendixYCarrier

open scoped BigOperators

namespace TASA.AppendixY.Zoom

-- X.7.4: pointwise split, derived from the native Pell closure test.
theorem coprime_product (a m p : ℕ) :
    Nat.Coprime a (m*p) ↔ Nat.Coprime a m ∧ Nat.Coprime a p := by
  constructor
  · intro h
    constructor
    · exact h.coprime_dvd_right (dvd_mul_right m p)
    · exact h.coprime_dvd_right (dvd_mul_left p m)
  · rintro ⟨hm,hp⟩
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    rcases (hq.dvd_mul.mp hd) with hd | hd
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hd⟩) hm
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hd⟩) hp

theorem bit_split (a m p : ℕ) (ha : 0 < a) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_bit a (m*p) = Y_bit a m -
      (if p ∣ a then Y_bit (a/p) m else 0) := by
  by_cases hd : p ∣ a
  · have he := Nat.div_mul_cancel hd
    have hq : 0 < a/p := Nat.pos_of_ne_zero (fun hz => by
      have hh : a = 0 := by
        calc
          a = a/p*p := he.symm
          _ = 0 := by rw [hz,zero_mul]
      exact (Nat.ne_of_gt ha) hh)
    have hnot : ¬ Nat.Coprime a p := by
      intro h
      exact (hp.dvd_iff_not_coprime.mp hd) h.symm
    have hnot' : ¬ Nat.Coprime a (m*p) :=
      fun h => hnot ((coprime_product a m p).mp h).2
    have hh : Nat.Coprime a m ↔ Nat.Coprime (a/p) m := by
      constructor
      · intro h
        exact h.coprime_dvd_left ⟨p,he.symm⟩
      · intro h
        have h' := (coprime_product m (a/p) p).mpr ⟨h.symm,hc.symm⟩
        rw [he] at h'
        exact h'.symm
    rw [Y_bit_native a (m*p) ha, Y_bit_native a m ha,
      Y_bit_native (a/p) m hq, if_pos hd]
    change (if Nat.Coprime a (m*p) then (1:ℤ) else 0) =
      (if Nat.Coprime a m then 1 else 0) -
      (if Nat.Coprime (a/p) m then 1 else 0)
    by_cases h : Nat.Coprime a m
    · simp only [if_neg hnot', if_pos h, if_pos (hh.mp h), sub_self]
    · have hq' : ¬ Nat.Coprime (a/p) m := fun h' => h (hh.mpr h')
      simp only [if_neg hnot', if_neg h, if_neg hq', sub_zero]
  · have hcp : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [Y_bit_native a (m*p) ha, Y_bit_native a m ha, if_neg hd]
    change (if Nat.Coprime a (m*p) then (1:ℤ) else 0) =
      (if Nat.Coprime a m then 1 else 0)-0
    by_cases h : Nat.Coprime a m
    · have h' := (coprime_product a m p).mpr ⟨h,hcp⟩
      simp only [if_pos h', if_pos h, sub_zero]
    · have h' : ¬ Nat.Coprime a (m*p) :=
        fun h' => h ((coprime_product a m p).mp h').1
      simp only [if_neg h', if_neg h, sub_zero]

theorem count_succ (m x : ℕ) :
    Y_count m (x+1) = Y_count m x + Y_bit (x+1) m := by
  unfold Y_count
  rw [Finset.sum_range_succ]

-- X.11 equation 37: actual prefix recurrence, not an assumed count update.
theorem count_split (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count (m*p) X = Y_count m X - Y_count m (X/p) := by
  induction X with
  | zero => simp [Y_count]
  | succ x ih =>
    rw [count_succ, ih, bit_split (x+1) m p (by omega) hp hc,
      count_succ m x]
    by_cases hd : p ∣ x+1
    · simp only [if_pos hd, Nat.succ_div_of_dvd hd, count_succ]
      ring
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd]
      ring

-- The eliminated prefix is exactly the previous state at the smaller horizon.
theorem internal_reference (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count m X - Y_count (m*p) X = Y_count m (X/p) := by
  rw [count_split m p X hp hc]
  ring

theorem internal_reference_bound (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    0 ≤ Y_count m X - Y_count (m*p) X ∧
      Y_count m X - Y_count (m*p) X ≤ (X/p : ℕ) := by
  rw [internal_reference m p X hp hc]
  exact Y_count_bounds m (X/p)

-- Telescope actual successive states with no external reference.
theorem history_balance (m : ℕ → ℕ) (X J : ℕ) :
    Y_count (m 0) X = Y_count (m J) X +
      ∑ j ∈ Finset.range J, (Y_count (m j) X - Y_count (m (j+1)) X) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

theorem history_split (m p : ℕ → ℕ) (X J : ℕ)
    (hstep : ∀ j, m (j+1) = m j * p j)
    (hp : ∀ j, Nat.Prime (p j))
    (hc : ∀ j, Nat.Coprime (p j) (m j)) :
    Y_count (m 0) X = Y_count (m J) X +
      ∑ j ∈ Finset.range J, Y_count (m j) (X/p j) := by
  rw [history_balance m X J]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hstep j, internal_reference (m j) (p j) X (hp j) (hc j)]

#print axioms bit_split
#print axioms count_split
#print axioms internal_reference_bound
#print axioms history_split

end TASA.AppendixY.Zoom
