import TASA.W11

namespace TASA

section MetaPellW11

def Meta_Pell_H (v : ℤ × ℤ) : ℤ × ℤ := (v.1,-v.2)

theorem Meta_Pell_reflection (x y : ℤ) :
    Meta_Pell_H (Meta_Pell_H (x,y)) = (x,y) ∧
    Q (Meta_Pell_H (x,y)) = Q (x,y) ∧
    Meta_Pell_H (3*x+4*(-y),2*x+3*(-y)) =
      (3*x-4*y,-2*x+3*y) := by
  refine ⟨?_,?_,?_⟩
  · simp [Meta_Pell_H]
  · unfold Meta_Pell_H Q
    dsimp
    ring
  · apply Prod.ext <;> simp [Meta_Pell_H] <;> ring

theorem Meta_K20_W11_phase (k : ZMod 6) :
    K20_reduce (-k) = W11_reflect (K20_reduce k) ∧
    K20_reduce (k+1) = W11_shift (K20_reduce k) ∧
    pOrbit 5 (-k).val = ((pOrbit 5 k.val).1,-(pOrbit 5 k.val).2) ∧
    areaMod 5 (pOrbit 5 (-k).val) = -areaMod 5 (pOrbit 5 k.val) := by
  revert k
  decide

theorem Meta_W0_W11_operator (f : ZMod 3 → ℤ) (j : ZMod 3) :
    centralCycle 3 f j = W11_diff f j := by rfl

end MetaPellW11
#print axioms W11_address_certificate
#print axioms W11_discrete_polarity
#print axioms Meta_Pell_reflection
#print axioms Meta_K20_W11_phase
#print axioms Meta_W0_W11_operator

end TASA
