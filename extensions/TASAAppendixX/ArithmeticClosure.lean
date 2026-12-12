import TASAAppendixX.ResidualClosure
import TASAAppendixX.DirichletTransfer

namespace TASAAppendixX
open TASA
open scoped BigOperators

-- A search uses the two entries of the Pell return, not the full return modulus.
theorem X9_search_entries (a M : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N M) =
      Nat.gcd (Nat.gcd (MPH_N a) (MPH_x M-1).natAbs) (MPH_y M).natAbs := by
  change Nat.gcd (MPH_N a) (Nat.gcd (MPH_x M-1).natAbs (MPH_y M).natAbs)=_
  exact (Nat.gcd_assoc _ _ _).symm

theorem gcd_reduce_right (m x : ℕ) : Nat.gcd m (x%m)=Nat.gcd m x := by
  rw [Nat.gcd_comm m (x%m),← Nat.gcd_rec m x]

theorem gcd_three_reduce (m x y : ℕ) :
    Nat.gcd (Nat.gcd m (x%m)) (y%m)=Nat.gcd (Nat.gcd m x) y := by
  rw [gcd_reduce_right m x]
  have he (t : ℕ) : Nat.gcd (Nat.gcd m x) t=Nat.gcd (Nat.gcd m t) x := by
    rw [Nat.gcd_assoc,Nat.gcd_comm x t,← Nat.gcd_assoc]
  rw [he (y%m),gcd_reduce_right m y,← he y]

theorem X9_modular_search (a M : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N M) =
      Nat.gcd (Nat.gcd (MPH_N a) ((MPH_x M-1).natAbs % MPH_N a))
        ((MPH_y M).natAbs % MPH_N a) := by
  rw [gcd_three_reduce,X9_search_entries]

theorem X9_modular_admission (a M : ℕ) (hM : 0 < M) :
    Nat.gcd (Nat.gcd (MPH_N a) ((MPH_x M-1).natAbs % MPH_N a))
        ((MPH_y M).natAbs % MPH_N a)=2 ↔ Nat.Coprime M a := by
  rw [← X9_modular_search]
  exact pell_survives_iff M a hM

-- The least common multiple of 1,...,h has exactly the required prime support.
def lcmHorizon : ℕ → ℕ
  | 0 => 1
  | h+1 => Nat.lcm (lcmHorizon h) (h+1)

theorem lcmHorizon_pos (h : ℕ) : 0 < lcmHorizon h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [lcmHorizon]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih.ne' (by omega))

theorem prime_dvd_lcm_iff (p a b : ℕ) (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hl : Nat.lcm a b ∣ a*b :=
      Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    exact hp.dvd_mul.mp (h.trans hl)
  · rintro (ha|hb)
    · exact ha.trans (Nat.dvd_lcm_left a b)
    · exact hb.trans (Nat.dvd_lcm_right a b)

theorem X12_lcm_horizon (h : ℕ) : Horizon (lcmHorizon h) h := by
  intro p hp
  induction h with
  | zero =>
    simp [lcmHorizon,hp.not_dvd_one,show ¬p≤0 by have := hp.pos; omega]
  | succ h ih =>
    rw [lcmHorizon,prime_dvd_lcm_iff p _ _ hp,ih]
    constructor
    · rintro (hle|hd)
      · omega
      · exact Nat.le_of_dvd (by omega) hd
    · intro hle
      by_cases hh : p≤h
      · exact Or.inl hh
      · have he : p=h+1 := by omega
        exact Or.inr (by rw [← he])

theorem X12_lcm_count (h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) :
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (lcmHorizon h)*(X : ℚ)+phaseError (lcmHorizon h) X := by
  rw [← X12_primeCount_mathlib X,← X12_primeCount_mathlib h]
  exact X12_residual_count (lcmHorizon h) h X (lcmHorizon_pos h)
    (X12_lcm_horizon h) hh hX hb

-- At step J all and only primes strictly below the next prime are present.
theorem X12_zoom_horizon (J : ℕ) :
    Horizon (zoomLevel J).val (zoomPrime J-1) := by
  intro q hq
  constructor
  · intro hd
    obtain ⟨i,hi,he⟩ := (X9_level_prime_factors q hq J).mp hd
    have ht := X9_zoom_strict hi
    rw [he] at ht
    omega
  · intro h
    have hp := (X9_zoom_prime J).two_le
    have hlt : q < zoomPrime J := by omega
    exact X9_no_skip (zoomLevel J).val (zoomLevel J).property q hq hlt

-- Keep previously identified primes as a separate finite register.
noncomputable def knownPrimeCount (J v : ℕ) : ℤ :=
  ∑ i ∈ Finset.range J, if zoomPrime i≤v then 1 else 0

noncomputable def aggregateCount (J v : ℕ) : ℤ :=
  (countNodes (zoomLevel J).val v : ℤ)-1+knownPrimeCount J v

theorem knownPrimeCount_full (J v : ℕ) (hv : zoomPrime J-1≤v) :
    knownPrimeCount J v=(J : ℤ) := by
  unfold knownPrimeCount
  calc
    (∑ i ∈ Finset.range J, if zoomPrime i≤v then (1:ℤ) else 0) =
        ∑ _i ∈ Finset.range J, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := X9_zoom_strict (Finset.mem_range.mp hi)
      rw [if_pos (by omega)]
    _ = _ := by simp

theorem X12_aggregate_step (J v : ℕ) :
    aggregateCount (J+1) v=aggregateCount J v-
      (countNodes (zoomLevel J).val (v/zoomPrime J) : ℤ)+
        (if zoomPrime J≤v then 1 else 0) := by
  have hc : (countNodes ((zoomLevel J).val*zoomPrime J) v : ℤ)+
      (countNodes (zoomLevel J).val (v/zoomPrime J) : ℤ)=
      (countNodes (zoomLevel J).val v : ℤ) := by
    exact_mod_cast X11_count_conservation (zoomLevel J).val (zoomPrime J) v
      (X9_zoom_prime J) (X9_next_coprime _ _)
  unfold aggregateCount knownPrimeCount
  rw [X9_zoom_mul,Finset.sum_range_succ]
  linarith

theorem X12_aggregate_below_square (J v : ℕ) (hv : v<zoomPrime J^2) :
    aggregateCount (J+1) v=aggregateCount J v := by
  have hp := X9_zoom_prime J
  have hq : v/zoomPrime J<zoomPrime J :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hv)
  rw [X12_aggregate_step]
  by_cases h : zoomPrime J≤v
  · have hpos : 1≤v/zoomPrime J :=
      (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using h)
    have hc := X12_count_small (zoomLevel J).val (zoomPrime J-1)
      (v/zoomPrime J) (X12_zoom_horizon J) hpos (by omega)
    rw [hc,if_pos h]
    push_cast
    ring
  · have hz : v/zoomPrime J=0 := Nat.div_eq_of_lt (by omega)
    rw [hz,if_neg h]
    simp [countNodes]

theorem X12_aggregate_above_square (J v : ℕ) (hv : zoomPrime J^2≤v) :
    aggregateCount (J+1) v=aggregateCount J v-
      aggregateCount J (v/zoomPrime J)+aggregateCount J (zoomPrime J-1) := by
  have hp := X9_zoom_prime J
  have hq : zoomPrime J≤v/zoomPrime J :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_two] using hv)
  have hle : v/zoomPrime J≤v := Nat.div_le_self _ _
  have hc := X12_count_small (zoomLevel J).val (zoomPrime J-1)
    (zoomPrime J-1) (X12_zoom_horizon J) (by have := hp.two_le; omega) le_rfl
  rw [X12_aggregate_step,if_pos (hq.trans hle)]
  unfold aggregateCount
  have hvfull := knownPrimeCount_full J v (by omega)
  have hqfull := knownPrimeCount_full J (v/zoomPrime J) (by omega)
  have hpfull := knownPrimeCount_full J (zoomPrime J-1) le_rfl
  rw [hc,hvfull,hqfull,hpfull]
  push_cast
  ring

#print axioms X9_modular_search
#print axioms X9_modular_admission
#print axioms X12_lcm_horizon
#print axioms X12_lcm_count
#print axioms X12_zoom_horizon
#print axioms X12_aggregate_below_square
#print axioms X12_aggregate_above_square

end TASAAppendixX
