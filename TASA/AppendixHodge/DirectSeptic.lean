import TASA.AppendixHodge.AlgebraicHistory

/-!
Direct calculation on the Fermat septic fourfold, without a covering
source. The geometric comparison and the independent character count
are in DIRECT-SEPTIC.md and direct_septic.py.
-/
namespace UDG.HodgeAudit
open scoped BigOperators

/-- Degree seven is represented by the existing binary register at
level three, with the original projective zero locus unchanged. -/
theorem septic_register_equation {F : Type*} [Field F] :
    ∃ w : Fin 6 → Fin 6 → RegisterIndex (Fin 6) 3,
      ∀ x : Fin 6 → F, (∃ i, x i ≠ 0) →
        ((∀ a, (∑ i, registerLift x 3 (w a i)) = 0) ↔
          (∑ i, x i ^ 7) = 0) := by
  obtain ⟨w, hw⟩ := register_polynomial_equation_iff
    (F := F) (ι := Fin 6) (σ := Fin 6) 3 7
    (fun i => List.replicate 7 i) (by intro i; simp)
    (by norm_num) (fun _ => 1)
  refine ⟨w, ?_⟩
  intro x hx
  have hp (t : F) : t ^ 7 = t * (t * (t * (t * (t * (t * t))))) := by ring
  simpa [List.map_replicate, List.prod_replicate, hp] using hw x hx

/-- A complementary pair cancels in the degree-seven equation. -/
theorem septic_pair_cancellation {R : Type*} [CommRing R]
    (x ζ : R) (hζ : ζ^7 = 1) :
    (-ζ*x)^7 + x^7 = 0 := by
  calc
    (-ζ*x)^7 + x^7 = -(ζ^7*x^7) + x^7 := by ring
    _ = 0 := by rw [hζ]; ring

/-- Three complementary pairs give a plane on the same hypersurface. -/
theorem septic_plane_equation {R : Type*} [CommRing R]
    (x y z a b c : R) (ha : a^7 = 1) (hb : b^7 = 1) (hc : c^7 = 1) :
    ((-a*x)^7 + x^7) + ((-b*y)^7 + y^7) + ((-c*z)^7 + z^7) = 0 := by
  simp only [septic_pair_cancellation x a ha, septic_pair_cancellation y b hb,
      septic_pair_cancellation z c hc, add_zero]

/-- The non-diagonal septic example restricted to the two complementary
linear cuts. The retained degree-six factor is explicit for any coefficient
t; no choice of a covering variety is involved. -/
theorem septic_residual_factorization {R : Type*} [CommRing R]
    (a b c d t : R) :
    a^7 + (-a)^7 + b^7 + (-b)^7 + c^7 + d^7 + t*(c+d)*a^6 =
      (c+d)*(c^6-c^5*d+c^4*d^2-c^3*d^3+c^2*d^4-c*d^5+d^6+t*a^6) := by
  ring

/-- Independently of the planes, the residue readouts at the three
multipliers 1, 2, 3 force the three complementary multiplicities.
The other three unit multipliers are their negatives. -/
theorem septic_residue_balance (b₁ b₂ b₃ b₄ b₅ b₆ : ℤ)
    (hs : b₁+b₂+b₃+b₄+b₅+b₆ = 6) :
    (b₁+2*b₂+3*b₃+4*b₄+5*b₅+6*b₆ = 21 ∧
     2*b₁+4*b₂+6*b₃+b₄+3*b₅+5*b₆ = 21 ∧
     3*b₁+6*b₂+2*b₃+5*b₄+b₅+4*b₆ = 21) ↔
    (b₁=b₆ ∧ b₂=b₅ ∧ b₃=b₄) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The six rational trace combinations in one character orbit have
the positive quadratic form of 7I-J after removing the common factor. -/
theorem septic_trace_gram_identity (a b c d e f : ℚ) :
    7*(a^2+b^2+c^2+d^2+e^2+f^2) - (a+b+c+d+e+f)^2 =
    a^2+b^2+c^2+d^2+e^2+f^2 +
    (a-b)^2+(a-c)^2+(a-d)^2+(a-e)^2+(a-f)^2+
    (b-c)^2+(b-d)^2+(b-e)^2+(b-f)^2+
    (c-d)^2+(c-e)^2+(c-f)^2+(d-e)^2+(d-f)^2+(e-f)^2 := by
  ring

#print axioms septic_register_equation
#print axioms septic_pair_cancellation
#print axioms septic_plane_equation
#print axioms septic_residual_factorization
#print axioms septic_residue_balance
#print axioms septic_trace_gram_identity

end UDG.HodgeAudit
