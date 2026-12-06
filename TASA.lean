import Mathlib

namespace TASA

def compressed {D C : Type*} (i : D → C) (p : C → D)
    (L : C → C) : D → D := p ∘ L ∘ i

theorem compression_defect {D C : Type*} [AddCommGroup D]
    (i : D → C) (p : C → D) (A B : C → C) (x : D) :
    compressed i p (A ∘ B) x -
      compressed i p A (compressed i p B x) =
    p (A (B (i x))) - p (A (i (p (B (i x))))) := by
  rfl

theorem composition_exact {D C : Type*}
    (i : D → C) (p : C → D) (A B : C → C)
    (h : ∀ x, i (p (B (i x))) = B (i x)) :
    compressed i p (A ∘ B) =
      compressed i p A ∘ compressed i p B := by
  funext x
  change p (A (B (i x))) = p (A (i (p (B (i x)))))
  rw [h x]

theorem K19 (a b c d : ℤ) :
    (a*a + b*c) - a*a = b*c ∧
      b*c = -(a*a - (a+d)*a + (a*d-b*c)) := by
  constructor <;> ring

def T (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 2*v.2, v.1 + v.2)
def Tinverse (v : ℤ × ℤ) : ℤ × ℤ := (-v.1 + 2*v.2, v.1 - v.2)
def Q (v : ℤ × ℤ) : ℤ := v.1^2 - 2*v.2^2

theorem pell_invariant (v : ℤ × ℤ) : Q (T v) = -Q v := by
  unfold Q T
  dsimp
  ring

theorem T_inverse (v : ℤ × ℤ) : Tinverse (T v) = v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> simp [Tinverse, T] <;> ring

theorem T_square (x y : ℤ) :
    T (T (x,y)) = (3*x+4*y,2*x+3*y) := by
  apply Prod.ext <;> simp [T] <;> ring

def orbit : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => T (orbit n)

theorem orbit_invariant (n : ℕ) : Q (orbit n) = (-1 : ℤ)^n := by
  induction n with
  | zero => norm_num [orbit, Q]
  | succ n ih =>
    rw [orbit, pell_invariant, ih, pow_succ]
    ring

#print axioms compression_defect
#print axioms composition_exact
#print axioms K19
#print axioms pell_invariant
#print axioms orbit_invariant


section LinearDefect
variable {R D C : Type*} [Ring R]
  [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]

theorem linear_defect (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (A B : C →ₗ[R] C) (x : D) :
    p (A (B (i x))) - p (A (i (p (B (i x))))) =
      p (A (B (i x) - i (p (B (i x))))) := by
  simp only [map_sub]

theorem projection_idempotent (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (h : ∀ x, p (i x) = x) (y : C) :
    i (p (i (p y))) = i (p y) := by
  rw [h (p y)]

theorem residual_in_kernel (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (h : ∀ x, p (i x) = x) (y : C) :
    p (y - i (p y)) = 0 := by
  rw [map_sub, h, sub_self]

end LinearDefect

#print axioms linear_defect
#print axioms projection_idempotent
#print axioms residual_in_kernel


section K20

def Pmod (m : ℕ) (v : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (3*v.1+4*v.2, 2*v.1+3*v.2)

def areaMod (m : ℕ) (v : ZMod m × ZMod m) : ZMod m :=
  2*v.1*v.2

def pOrbit (m : ℕ) : ℕ → ZMod m × ZMod m
  | 0 => (1,0)
  | n+1 => Pmod m (pOrbit m n)

theorem K20_half_period (v : ZMod 5 × ZMod 5) :
    (Pmod 5)^[3] v = (-v.1,-v.2) := by
  revert v
  decide

theorem K20_full_period (v : ZMod 5 × ZMod 5) :
    (Pmod 5)^[6] v = v := by
  revert v
  decide

theorem K20_exact_period :
    (∀ n : Fin 5, pOrbit 5 (n.val+1) ≠ pOrbit 5 0) ∧
      pOrbit 5 6 = pOrbit 5 0 := by
  decide

theorem K20_area_sign (v : ZMod 5 × ZMod 5) :
    areaMod 5 (-v.1,-v.2) = areaMod 5 v := by
  unfold areaMod
  dsimp
  ring

theorem K20_area_word :
    (List.range 6).map (fun n => areaMod 5 (pOrbit 5 n)) =
      [0,2,3,0,2,3] := by
  decide

theorem K20_area_period (n : ℕ) :
    areaMod 5 (pOrbit 5 (n+3)) = areaMod 5 (pOrbit 5 n) := by
  change areaMod 5 ((Pmod 5)^[3] (pOrbit 5 n)) = _
  rw [K20_half_period, K20_area_sign]

end K20

#print axioms K20_half_period
#print axioms K20_full_period
#print axioms K20_exact_period
#print axioms K20_area_sign
#print axioms K20_area_word
#print axioms K20_area_period

end TASA
