import TASA.AppendixYMain

open scoped BigOperators

namespace TASA.AppendixY

-- A precise specification of the constructive output, not of RH.
def Y_spec (X : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ a : ℕ, a ≤ X → f a = if Nat.Prime a then 1 else 0

def Y_native (X : ℕ) : ℕ → ℤ := Y_horizonBit (Nat.sqrt X)

theorem Y_native_exact (X : ℕ) : Y_spec X (Y_native X) :=
  (Y_main_all X).1

-- The supplied observation can be arbitrary, including a constant.
theorem Y_observation_elimination {A : Type*} (obs : ℕ → A) (X : ℕ) :
    Y_spec X (fun a => (fun (n : ℕ) (_ : A) => Y_native X n) a (obs a)) :=
  Y_native_exact X

theorem Y_existence_native : ∃ f : ℕ → ℕ → ℤ, ∀ X, Y_spec X (f X) :=
  ⟨Y_native, Y_native_exact⟩

theorem Y_necessity_contradiction
    (H : ¬ ∃ f : ℕ → ℕ → ℤ, ∀ X, Y_spec X (f X)) : False :=
  H Y_existence_native

-- X.15: one finite periodic observation cannot classify primality.
theorem Y_periodic_obstruction {A : Type*} (obs : ℕ → A) (L : ℕ)
    (hL : 0 < L) (hp : ∀ a, obs (a+L) = obs a) :
    ¬ ∃ d : A → ℤ, ∀ a, d (obs a) = Y_primeBit a := by
  rintro ⟨d,hd⟩
  have he : obs (2+L+L) = obs 2 := by rw [hp, hp]
  have hn : ¬ Nat.Prime (2+L+L) := by
    intro h
    have hv : 2 ∣ 2+L+L := ⟨1+L, by omega⟩
    rcases (Nat.dvd_prime h).mp hv with h1 | h2
    · omega
    · omega
  have h2 := hd 2
  have hb := hd (2+L+L)
  rw [he] at hb
  simp [Y_primeBit_correct, show Nat.Prime 2 by decide] at h2
  simp [Y_primeBit_correct, hn] at hb
  omega

-- X.10.3: multiplication by a nonzero factor preserves the zero set.
theorem Y_zero_fibre {A F : Type*} [Field F] (f g : A → F)
    (hn : ∀ x, g x ≠ 0) :
    ∀ x, g x * f x = 0 ↔ f x = 0 := by
  intro x
  simp [mul_eq_zero, hn x]

-- X.8.4: a concrete count collision for intervals of the same length.
theorem Y_density_collision :
    Y_count 30 6 = 1 ∧ Y_count 30 12 - Y_count 30 6 = 2 := by
  simp only [Y_count, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Y_bit_native 1 30 (by decide),
    Y_bit_native 2 30 (by decide),
    Y_bit_native 3 30 (by decide),
    Y_bit_native 4 30 (by decide),
    Y_bit_native 5 30 (by decide),
    Y_bit_native 6 30 (by decide),
    Y_bit_native 7 30 (by decide),
    Y_bit_native 8 30 (by decide),
    Y_bit_native 9 30 (by decide),
    Y_bit_native 10 30 (by decide),
    Y_bit_native 11 30 (by decide),
    Y_bit_native 12 30 (by decide)]
  decide

-- X.2: scalar determinant does not identify a state or its successor.
theorem Y_scalar_collision :
    ((3 : ℤ)^2-2*2^2 = (17 : ℤ)^2-2*12^2) ∧
    (3+2*2 : ℤ) ≠ 17+2*12 := by decide

-- X.16: finite point values need not distinguish weighted words.
def Y_polynomial (z : ℚ) : ℚ := z-5*z^2+6*z^3

theorem Y_point_collision :
    Y_polynomial (1/2) = 0 ∧ Y_polynomial (1/3) = 0 ∧
    Y_polynomial 1 ≠ 0 := by norm_num [Y_polynomial]

-- The certified output and its phase bound are independent of any observation.
theorem Y_constructive_audit (X : ℕ) :
    Y_spec X (Y_native X) ∧
    Y_horizonCount (Nat.sqrt X) X = Y_primeCount X ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) :=
  Y_main_all X

#print axioms Y_necessity_contradiction
#print axioms Y_periodic_obstruction
#print axioms Y_constructive_audit

end TASA.AppendixY
