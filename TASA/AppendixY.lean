import TASA.ClosureAudit
import Mathlib

open scoped BigOperators

namespace TASA.AppendixY

theorem Y_N_one : MPH_N 1 = 2 := by decide

theorem Y_order_injective (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : MPH_N a = MPH_N b) : a = b := by
  calc
    a = orderOf (MPH_modP (MPH_N a)) := (MPH_exact_order a ha).symm
    _ = orderOf (MPH_modP (MPH_N b)) := by rw [h]
    _ = b := MPH_exact_order b hb

theorem Y_coprime (a b : ℕ) (ha : 0 < a) :
    Nat.gcd (MPH_N a) (MPH_N b) = 2 ↔ Nat.gcd a b = 1 := by
  rw [GC_N_gcd, ← Y_N_one]
  constructor
  · intro h
    have hg : 0 < Nat.gcd a b := by
      by_contra hn
      have hz : Nat.gcd a b = 0 := by omega
      have hd := Nat.gcd_dvd_left a b
      rw [hz] at hd
      simp at hd
      omega
    exact Y_order_injective _ _ hg (by decide) h
  · intro h
    rw [h]

def Y_bit (a m : ℕ) : ℤ :=
  if Nat.gcd (MPH_N a) (MPH_N m) = 2 then 1 else 0

theorem Y_bit_native (a m : ℕ) (ha : 0 < a) :
    Y_bit a m = if Nat.gcd a m = 1 then 1 else 0 := by
  unfold Y_bit
  simp only [Y_coprime a m ha]

def Y_res (m c x s : ℤ) : ℤ := m*s-c*x

theorem Y_res_step (m c p x q t s u : ℤ) (hx : x = p*q+t) :
    Y_res (m*p) ((p-1)*c) x (s-u) =
      p*Y_res m c x s-p*Y_res m c q u+c*t := by
  unfold Y_res
  rw [hx]
  ring

theorem Y_res_period (m c x s : ℤ) :
    Y_res m c (x+m) (s+c) = Y_res m c x s := by
  unfold Y_res
  ring

theorem Y_res_decode (m c x s b : ℤ) :
    Y_res m c (x+1) (s+b)-Y_res m c x s+c = m*b := by
  unfold Y_res
  ring

attribute [-instance] Int.instNormedCommRing in
theorem Y_cap_upper (m c r s : ℤ) (hc : 0 ≤ c) (hcm : c ≤ m)
    (hsc : s ≤ c) (hsr : s ≤ r) :
    Y_res m c r s ≤ c*(m-c) := by
  unfold Y_res
  nlinarith [mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hsc),
    mul_nonneg hc (sub_nonneg.mpr hsr)]

attribute [-instance] Int.instNormedCommRing in
theorem Y_cap_bound (m c r s : ℤ) (hc : 0 ≤ c) (hcm : c ≤ m)
    (hs : 0 ≤ s) (hsc : s ≤ c) (hsr : s ≤ r)
    (hcomp : r-s ≤ m-c) : |Y_res m c r s| ≤ c*(m-c) := by
  have hu := Y_cap_upper m c r s hc hcm hsc hsr
  have hl := Y_cap_upper m (m-c) r (r-s) (by linarith)
    (by linarith) hcomp (by linarith)
  unfold Y_res at *
  apply abs_le.mpr
  constructor
  · nlinarith
  · exact hu

theorem Y_signed_branch_bound (A B : Finset ℕ) (f : ℕ → ℚ)
    (hA : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ 1)
    (hB : ∀ b ∈ B, 0 ≤ f b ∧ f b ≤ 1)
    (hcard : A.card = B.card) :
    |(∑ a ∈ A, f a) - (∑ b ∈ B, f b)| ≤ (A.card : ℚ) := by
  have ha0 : 0 ≤ ∑ a ∈ A, f a := Finset.sum_nonneg fun a ha => (hA a ha).1
  have hb0 : 0 ≤ ∑ b ∈ B, f b := Finset.sum_nonneg fun b hb => (hB b hb).1
  have ha1 : (∑ a ∈ A, f a) ≤ (A.card : ℚ) := by
    calc
      _ ≤ ∑ a ∈ A, (1 : ℚ) := Finset.sum_le_sum fun a ha => (hA a ha).2
      _ = _ := by simp
  have hb1 : (∑ b ∈ B, f b) ≤ (A.card : ℚ) := by
    calc
      _ ≤ ∑ b ∈ B, (1 : ℚ) := Finset.sum_le_sum fun b hb => (hB b hb).2
      _ = _ := by simp [hcard]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Y_weight_clear (D n x k l w : ℚ) (hn : n ≠ 0) (hx : x ≠ 0)
    (hDn : D = n*k) (hDx : D = x*l) :
    D*(w*(1/n-1/x)) = w*(k-l) := by
  have hn' : D/n = k := (div_eq_iff hn).2 (by linarith only [hDn])
  have hx' : D/x = l := (div_eq_iff hx).2 (by linarith only [hDx])
  calc
    _ = w*(D/n-D/x) := by ring
    _ = _ := by rw [hn',hx']

def Y_coeff (K : Finset ℕ) (w : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ K, w p k

theorem Y_collect_powers (A K : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ p ∈ A, ∑ k ∈ K, w p k * Real.log (p : ℝ)) =
      ∑ p ∈ A, Y_coeff K w p * Real.log (p : ℝ) := by
  apply Finset.sum_congr rfl
  intro p hp
  unfold Y_coeff
  rw [Finset.sum_mul]

theorem Y_log_product (A : Finset ℕ) (c : ℕ → ℕ)
    (hpos : ∀ p ∈ A, 0 < p) :
    Real.log (∏ p ∈ A, (p : ℝ) ^ c p) =
      ∑ p ∈ A, (c p : ℝ)*Real.log (p : ℝ) := by
  have hn : ∀ p ∈ A, (p : ℝ)^c p ≠ 0 := by
    intro p hp
    have h : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpos p hp
    exact pow_ne_zero _ (ne_of_gt h)
  rw [Real.log_prod (s := A) (f := fun p : ℕ => (p : ℝ)^c p) hn]
  simp only [Real.log_pow]

theorem Y_no_zeroinfo (a m p : ℕ)
    (ha : 0 < a) (h1 : Nat.gcd a m = 1) (h2 : Nat.gcd a (m*p) ≠ 1) :
    Y_bit a m = 1 ∧ Y_bit a (m*p) = 0 := by
  simp [Y_bit_native a m ha, Y_bit_native a (m*p) ha,h1,h2]

theorem Y_concrete_split : Y_bit 7 30 = 1 ∧ Y_bit 7 210 = 0 := by
  simp [Y_bit_native 7 30 (by decide),Y_bit_native 7 210 (by decide)]

-- Composition: the cleared coefficient ledger is a finite product readout.
theorem Y_ledger (A K : Finset ℕ) (w : ℕ → ℕ → ℝ) (D : ℝ) (c : ℕ → ℕ)
    (hpos : ∀ p ∈ A, 0 < p)
    (hclear : ∀ p ∈ A, (c p : ℝ) = D * Y_coeff K w p) :
    Real.log (∏ p ∈ A, (p : ℝ)^c p) =
      D * (∑ p ∈ A, ∑ k ∈ K, w p k * Real.log (p : ℝ)) := by
  rw [Y_log_product A c hpos, Y_collect_powers]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hclear p hp]
  ring

def Y_local (p t : ℕ) : Finset ℕ :=
  ((Finset.range p).erase 0).erase (t % p)

theorem Y_local_card (p t : ℕ) (hp : 0 < p) :
    (Y_local p t).card = if t % p = 0 then p-1 else p-2 := by
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp
  have ht : t % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt t hp)
  by_cases h : t % p = 0
  · simp [Y_local,h,Finset.card_erase_of_mem h0]
  · have hmem : t % p ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨h,ht⟩
    rw [Y_local,Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem h0,
      Finset.card_range,if_neg h]
    omega

theorem Y_product_card (A B : Finset ℕ) :
    (A ×ˢ B).card = A.card * B.card := Finset.card_product A B

theorem Y_centered_energy (A : Finset ℕ) (f : ℕ → ℤ) (M L : ℤ)
    (hM : (A.card : ℤ) = M) (hS : (∑ a ∈ A, f a) = L) :
    (∑ a ∈ A, (M*f a-L)^2) =
      M^2*(∑ a ∈ A, (f a)^2)-M*L^2 := by
  calc
    _ = ∑ a ∈ A, (M^2*(f a)^2-(2*M*L)*f a+L^2) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hM, hS]
      ring

#print axioms Y_ledger
#print axioms Y_local_card
#print axioms Y_centered_energy
#print axioms Y_coprime
#print axioms Y_cap_bound
#print axioms Y_signed_branch_bound
#print axioms Y_weight_clear
#print axioms Y_log_product

end TASA.AppendixY
