import TASA.Core
import TASA.W13
import TASA.W14
import TASA.W15
import TASA.W16

namespace TASA

section MetaReturn
variable {S D C : Type*} [Ring S]
  [AddCommGroup D] [Module S D] [AddCommGroup C] [Module S C]

-- Exact criterion for descent through a split linear readout.
theorem Meta_return_criterion (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A B : C →ₗ[S] C) (x : D) :
    compressed i p (A ∘ B) x = compressed i p A (compressed i p B x) ↔
      p (A (B (i x)-i (p (B (i x)))))=0 := by
  change p (A (B (i x))) = p (A (i (p (B (i x))))) ↔ _
  rw [← linear_defect i p A B x,sub_eq_zero]

theorem Meta_return_hidden (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A B : C →ₗ[S] C) (x : D) :
    p (B (i x)-i (p (B (i x))))=0 ∧
    compressed i p (A ∘ B) x - compressed i p A (compressed i p B x) =
      p (A (B (i x)-i (p (B (i x))))) := by
  exact ⟨residual_in_kernel i p h _,linear_defect i p A B x⟩

-- Kernel invariance is necessary and sufficient for faithful descent of A.
theorem Meta_kernel_descent (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : C →ₗ[S] C) :
    (∀ y : C, p (A y)=p (A (i (p y)))) ↔
    (∀ z : C, p z=0 → p (A z)=0) := by
  constructor
  · intro he z hz
    rw [he z,hz,map_zero,map_zero,map_zero]
  · intro hk y
    have hz := hk (y-i (p y)) (residual_in_kernel i p h y)
    simp only [map_sub] at hz
    exact sub_eq_zero.mp hz

-- Nonlinear readout: a pair in one fibre with different outputs obstructs every descent.
theorem Meta_fibre_obstruction {X Y Z : Type*} (p : X → Y) (F : X → Z)
    (a b : X) (hp : p a=p b) (hf : F a≠F b) :
    ¬ ∃ g : Y → Z, ∀ x, F x=g (p x) := by
  rintro ⟨g,hg⟩
  apply hf
  rw [hg a,hg b,hp]

end MetaReturn

-- W14's bilinear pair residual is the off-diagonal K19 return.
theorem Meta_W14_K19_return (a b : ℤ) :
    W14_p (W14_mul ((a : ℚ),(b : ℚ)) ((a : ℚ),(b : ℚ))) -
      (W14_p ((a : ℚ),(b : ℚ)))^2 =
      (((a*a+(2*b)*b)-a*a : ℤ) : ℚ) := by
  have hk := (K19 a (2*b) b a).1
  rw [hk,pow_two,W14_general_defect]
  push_cast
  ring

-- The two-channel average and W14 pair projection have the same quadratic return
-- after accounting for the factor two in the Pell pair multiplication.
theorem Meta_W13_W14_moment (a b : ℚ) :
    W14_p (W14_mul (0,a) (0,b))-W14_p (0,a)*W14_p (0,b) =
    2*((a*b+(-a)*(-b))/2) := by
  rw [W14_general_defect,(W13b_moments a b).2]
  ring

-- The opposite sign is exactly the characteristic polynomial evaluated at its
-- diagonal entry, not an identification of the two domains.
theorem Meta_W14_W15_factor :
    (W14_p (W14_mul W14_J W14_J)-(W14_p W14_J)^2) =
      -((W15_q.eval 1 : ℤ) : ℚ) := by
  rw [W14_quadratic_return,W15_factor_certificate.2]
  norm_num

-- Concrete W15 fibre obstruction using its independently proved point certificate.
theorem Meta_W15_fibre :
    ¬ ∃ d : ℚ → ℚ, ∀ f, W15_eval (W15_D f)=d (W15_eval f) := by
  rcases W15_point_certificate with ⟨ha,hb,hda,hdb⟩
  apply Meta_fibre_obstruction W15_eval (fun f => W15_eval (W15_D f)) W15_a W15_b
  · exact ha.trans hb.symm
  · rw [hda,hdb]
    norm_num

-- W16: an exact first-jet fibre obstruction, proved from its own certificate.
open Polynomial in
theorem Meta_W16_jet_fibre :
    ¬ ∃ g : ℚ × ℚ → ℚ, ∀ f : ℚ[X],
      f.eval 1=g (f.eval 0,f.derivative.eval 0) := by
  rcases W16_jet_collision with ⟨h0,h1,h2⟩
  exact Meta_fibre_obstruction
    (fun f : ℚ[X] => (f.eval 0,f.derivative.eval 0))
    (fun f : ℚ[X] => f.eval 1) (X^2) 0 (Prod.ext h0 h1) h2

#print axioms Meta_return_criterion
#print axioms Meta_return_hidden
#print axioms Meta_kernel_descent
#print axioms Meta_fibre_obstruction
#print axioms Meta_W14_K19_return
#print axioms Meta_W13_W14_moment
#print axioms Meta_W14_W15_factor
#print axioms Meta_W15_fibre
#print axioms Meta_W16_jet_fibre
end TASA
