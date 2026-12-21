import TASA.MetaHistory

/-!
Comparison layer for UDG-Hodge 1.0, intended for Lean 4.19.0 at frozen
revision d35611f. No assertion of the general Hodge conjecture.
The geometric identification of spaces and cycle maps is external to these
linear-algebra statements. No new assumptions introduced as declarations.
-/
namespace UDG.HodgeAudit

section
variable {R A C D E : Type*} [Ring R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]

/-- Every explicit identification of the exact correction eliminates
the corresponding difference after quotient readout. -/
theorem compensation_readout
    (p : C →ₗ[R] D) (d : E →ₗ[R] C)
    (hd : ∀ r : E, p (d r) = 0)
    (f a : C) (r : E) (h : f - a = d r) :
    p f = p a := by
  apply sub_eq_zero.mp
  calc
    p f - p a = p (f - a) := (map_sub p f a).symm
    _ = p (d r) := by rw [h]
    _ = 0 := hd r

/-- Independent injective dual readout and a right inverse of its
pairing matrix certify that the algebraic synthesis is surjective. -/
theorem intersection_certificate
    (s : A →ₗ[R] D) (a : D →ₗ[R] A) (b : A →ₗ[R] A)
    (ha : Function.Injective a)
    (h : ∀ y : A, a (s (b y)) = y) :
    Function.Surjective s := by
  intro x
  refine ⟨b (a x), ha ?_⟩
  exact h (a x)

/-- A split quotient and maps preserving exacts already satisfy TASA
history exactness at arbitrary history lengths. -/
theorem quotient_history_exact
    (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (h : ∀ x, p (i x) = x)
    (U : ℕ → C →ₗ[R] C)
    (hk : ∀ n z, p z = 0 → p (U n z) = 0)
    (n : ℕ) (x : D) : TASA.MH_error i p U n x = 0 :=
  TASA.Meta_history_exact i p h U hk n x

/-- Exact compensation with a cycle synthesis proves the desired image
equality, not merely equality of coordinate changes. -/
theorem compensated_synthesis_surjective
    (p : C →ₗ[R] D) (d : E →ₗ[R] C)
    (hd : ∀ r : E, p (d r) = 0)
    (s : A →ₗ[R] C) (f : D →ₗ[R] C)
    (hf : ∀ x : D, p (f x) = x)
    (hcomp : ∀ x : D, ∃ z : A, ∃ r : E, f x - s z = d r) :
    Function.Surjective (p.comp s) := by
  intro x
  obtain ⟨z, r, hr⟩ := hcomp x
  refine ⟨z, ?_⟩
  change p (s z) = x
  exact (compensation_readout p d hd (f x) (s z) r hr).symm.trans (hf x)

end

#print axioms compensation_readout
#print axioms intersection_certificate
#print axioms quotient_history_exact
#print axioms compensated_synthesis_surjective

end UDG.HodgeAudit
