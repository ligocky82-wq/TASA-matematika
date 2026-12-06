import Mathlib

namespace TASA

-- W12 is independent of every preceding witness.
abbrev W12_Mat2 (F : Type*) := Matrix (Fin 2) (Fin 2) F
def W12_A {F : Type*} [Ring F] : W12_Mat2 F := !![1,0;0,-1]
def W12_B {F : Type*} [Ring F] : W12_Mat2 F := !![0,1;1,0]

theorem W12_integer_certificate :
    (W12_A : W12_Mat2 ℤ)^2=1 ∧ (W12_B : W12_Mat2 ℤ)^2=1 ∧
    W12_A*W12_B= -(W12_B*W12_A : W12_Mat2 ℤ) ∧
    W12_A*W12_B-W12_B*W12_A=(!![0,2;-2,0] : W12_Mat2 ℤ) ∧
    ((W12_A : W12_Mat2 ℤ)+W12_B)^2=2 := by decide

theorem W12_spectral_polynomials {F : Type*} [CommRing F] (t : F) :
    Matrix.det (t • (1 : W12_Mat2 F)-W12_A)=t^2-1 ∧
    Matrix.det (t • (1 : W12_Mat2 F)-W12_B)=t^2-1 ∧
    Matrix.det (t • (1 : W12_Mat2 F)-(W12_A+W12_B))=t^2-2 := by
  constructor
  · rw [Matrix.det_fin_two]
    simp [W12_A,Matrix.one_apply]
    ring
  constructor
  · rw [Matrix.det_fin_two]
    simp [W12_B,Matrix.one_apply]
    ring
  · rw [Matrix.det_fin_two]
    simp [W12_A,W12_B,Matrix.one_apply]
    ring

private theorem W12_sign {F : Type*} [CommRing F] [IsDomain F]
    (a : F) (ha : a^2=1) : a=1 ∨ a= -1 := by
  have h : (a-1)*(a+1)=0 := by
    calc
      (a-1)*(a+1)=a^2-1 := by ring
      _ = 0 := by rw [ha,sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    calc
      a = (a+1)-1 := by ring
      _ = -1 := by rw [h]; ring

theorem W12_exact_residual {F : Type*} [CommRing F] [IsDomain F]
    (a b : F) (ha : a^2=1) (hb : b^2=1) :
    (a+b)^2-2=2 ∨ (a+b)^2-2= -2 := by
  rcases W12_sign a ha with h | h <;> rcases W12_sign b hb with g | g <;>
    rw [h,g] <;> norm_num

theorem W12_no_additive_spectral {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (a b c : F) (ha : a^2=1) (hb : b^2=1) (hc : c^2=2) : c ≠ a+b := by
  intro h
  rw [h] at hc
  rcases W12_exact_residual a b ha hb with e | e <;> rw [hc,sub_self] at e <;> norm_num at e

-- Linear expectation, independent of the spectral section.
def W12_average {F : Type*} [CommRing F] (rho X : W12_Mat2 F) : F :=
  Matrix.trace (rho*X)

theorem W12_average_add {F : Type*} [CommRing F] (rho X Y : W12_Mat2 F) :
    W12_average rho (X+Y)=W12_average rho X+W12_average rho Y := by
  simp [W12_average,mul_add,Matrix.trace_add]

theorem W12_no_spectral_section {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (v : W12_Mat2 F → F)
    (h : ∀ X, Matrix.det (v X • (1 : W12_Mat2 F)-X)=0) :
    v (W12_A+W12_B) ≠ v W12_A+v W12_B := by
  have ha := h W12_A
  have hb := h W12_B
  have hc := h (W12_A+W12_B)
  rw [(W12_spectral_polynomials (v W12_A)).1] at ha
  rw [(W12_spectral_polynomials (v W12_B)).2.1] at hb
  rw [(W12_spectral_polynomials (v (W12_A+W12_B))).2.2] at hc
  exact W12_no_additive_spectral _ _ _ (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)

#print axioms W12_integer_certificate
#print axioms W12_spectral_polynomials
#print axioms W12_no_additive_spectral
#print axioms W12_average_add
#print axioms W12_no_spectral_section
end TASA
