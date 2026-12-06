import Mathlib

namespace TASA
open Polynomial
open scoped BigOperators

-- Independent prime-power coefficient algebra.
noncomputable def W15_geom (c : ℤ) (J : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (J+1), (C c*X)^j

theorem W15_geometric_residual (c : ℤ) (J : ℕ) :
    (1-C c*X)*W15_geom c J=1-(C c*X)^(J+1) := by
  induction J with
  | zero => simp [W15_geom]
  | succ J ih =>
    have hg : W15_geom c (J+1) = W15_geom c J+(C c*X)^(J+1) := by
      unfold W15_geom
      rw [Finset.sum_range_succ]
    rw [hg,mul_add,ih,pow_succ (C c*X) (J+1)]
    ring

theorem W15_weighted_residual (p : ℚ) (hp : p ≠ 0) (k J : ℕ) :
    (p^k*(1/p^k))^(J+1)=1 := by
  rw [mul_one_div_cancel (pow_ne_zero k hp),one_pow]

-- Infinite formal inverse in the coefficient register, with a two-term convolution.
def W15_inverseCoeff (c : ℤ) (j : ℕ) := c^j
def W15_twoTermConv (c : ℤ) (g : ℕ → ℤ) (j : ℕ) :=
  match j with
  | 0 => g 0
  | n+1 => g (n+1)-c*g n

theorem W15_native_inverse (c : ℤ) (j : ℕ) :
    W15_twoTermConv c (W15_inverseCoeff c) j = if j=0 then 1 else 0 := by
  cases j with
  | zero => simp [W15_twoTermConv,W15_inverseCoeff]
  | succ n => simp [W15_twoTermConv,W15_inverseCoeff,pow_succ,mul_comm]

theorem W15_no_total_readout {F : Type*} [Field F]
    (a b : F) (ha : a=0) (hab : a*b=1) : False := by
  rw [ha,zero_mul] at hab
  exact zero_ne_one hab

-- D2 is the quotient at addresses 1,2. The omitted address is 4.
def W15_mul2 (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1,a.1*b.2+a.2*b.1)
def W15_F2 (a : ℤ × ℤ) : ℚ := (a.1 : ℚ)+(a.2 : ℚ)/4

theorem W15_truncated_assoc (a b c : ℤ × ℤ) :
    W15_mul2 (W15_mul2 a b) c=W15_mul2 a (W15_mul2 b c) := by
  apply Prod.ext <;> simp only [W15_mul2] <;> ring

theorem W15_truncated_defect :
    W15_F2 (1,1)*W15_F2 (1,-1)-W15_F2 (W15_mul2 (1,1) (1,-1))= -1/16 := by
  norm_num [W15_F2,W15_mul2]

theorem W15_escape :
    W15_mul2 (0,1) (0,1)=(0,0) ∧ (X : ℤ[X])*X ≠ 0 := by
  constructor
  · decide
  · exact mul_ne_zero X_ne_zero X_ne_zero

-- Point evaluation and Euler derivation on the prime-power polynomial algebra.
def W15_eval (f : ℚ[X]) : ℚ := f.eval (1/4)
noncomputable def W15_D (f : ℚ[X]) : ℚ[X] := X*f.derivative
noncomputable def W15_a : ℚ[X] := 1
noncomputable def W15_b : ℚ[X] := 1+X-C 4*X^2

theorem W15_derivation (f g : ℚ[X]) :
    W15_D (f*g)=W15_D f*g+f*W15_D g := by
  unfold W15_D
  rw [derivative_mul]
  ring

theorem W15_point_certificate :
    W15_eval W15_a=1 ∧ W15_eval W15_b=1 ∧
    W15_eval (W15_D W15_a)=0 ∧ W15_eval (W15_D W15_b)= -1/4 := by
  norm_num [W15_eval,W15_a,W15_b,W15_D,derivative_add,derivative_sub,derivative_mul,derivative_pow]

theorem W15_no_point_descent :
    ¬ ∃ d : ℚ → ℚ, ∀ f, W15_eval (W15_D f)=d (W15_eval f) := by
  rintro ⟨d,h⟩
  have ha := h W15_a
  have hb := h W15_b
  rcases W15_point_certificate with ⟨h1,h2,h3,h4⟩
  rw [h1,h3] at ha
  rw [h2,h4,← ha] at hb
  norm_num at hb

-- The two-term local Möbius inverse extracts positive prime powers.
theorem W15_prime_power_local (j : ℕ) :
    W15_twoTermConv 1 (fun n => (n : ℤ)) j=if j=0 then 0 else 1 := by
  cases j with
  | zero => norm_num [W15_twoTermConv]
  | succ n => simp [W15_twoTermConv]

-- Independent Pell polynomial relation versus scalar evaluation at one.
def W15_T : Matrix (Fin 2) (Fin 2) ℤ := !![1,2;1,1]
noncomputable def W15_q : ℤ[X] := X^2-C 2*X-1

theorem W15_factor_certificate :
    W15_T^2-2*W15_T-1=0 ∧ W15_q.eval 1= -2 := by
  constructor
  · decide
  · norm_num [W15_q]

theorem W15_no_factor_descent :
    ¬ ∃ h : Matrix (Fin 2) (Fin 2) ℤ → ℤ,
      h 0=0 ∧ h (W15_T^2-2*W15_T-1)=W15_q.eval 1 := by
  rintro ⟨h,h0,hq⟩
  rw [W15_factor_certificate.1,h0,W15_factor_certificate.2] at hq
  norm_num at hq

#print axioms W15_geometric_residual
#print axioms W15_native_inverse
#print axioms W15_truncated_defect
#print axioms W15_no_point_descent
#print axioms W15_prime_power_local
#print axioms W15_no_factor_descent
end TASA
