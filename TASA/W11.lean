import TASA.Core

namespace TASA

section W11
abbrev W11_Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev W11_Mat12 := Matrix (Fin 12) (Fin 12) ℤ

-- Native discrete phase addresses; matrices are derived representations.
def W11_shift (j : ZMod 3) : ZMod 3 := j+1
def W11_reflect (j : ZMod 3) : ZMod 3 := -j

theorem W11_address_certificate :
    (∀ j, W11_reflect (W11_reflect j)=j) ∧
    (∀ j, W11_reflect (W11_shift (W11_reflect j))=j-1) ∧
    W11_reflect 1 ≠ 1 := by decide

def W11_T : W11_Mat3 :=
  fun i j => if (j.val : ZMod 3)=W11_shift (i.val : ZMod 3) then 1 else 0
def W11_R : W11_Mat3 :=
  fun i j => if (j.val : ZMod 3)=W11_reflect (i.val : ZMod 3) then 1 else 0

private theorem W11_T_entries : W11_T = !![0,1,0;0,0,1;1,0,0] := by decide
private theorem W11_R_entries : W11_R = !![1,0,0;0,0,1;0,1,0] := by decide

def W11_diff {G : Type*} [AddGroup G] (f : ZMod 3 → G) (j : ZMod 3) : G :=
  f (j+1)-f (j-1)

theorem W11_discrete_polarity {G : Type*} [AddCommGroup G]
    (f : ZMod 3 → G) (j : ZMod 3) :
    W11_diff (f ∘ W11_reflect) (W11_reflect j) = -W11_diff f j := by
  have h1 : W11_reflect (W11_reflect j+1)=j-1 := by
    unfold W11_reflect
    ring
  have h2 : W11_reflect (W11_reflect j-1)=j+1 := by
    unfold W11_reflect
    ring
  simp only [W11_diff, Function.comp_apply, h1, h2]
  abel

def W11_D : W11_Mat3 := W11_T-W11_T.transpose

-- C: independent three-phase certificate.
theorem W11_phase_certificate :
    W11_R*W11_R=1 ∧ W11_T*W11_T.transpose=1 ∧
    W11_T.transpose*W11_T=1 ∧
    W11_R*W11_T*W11_R=W11_T.transpose ∧
    W11_R*W11_D*W11_R= -W11_D ∧ W11_D ≠ 0 := by
  unfold W11_D
  rw [W11_R_entries, W11_T_entries]
  decide

-- R: conjugation by an involution changes odd powers, not even ones.
theorem involution_power_transport {R : Type*} [Ring R]
    (s a : R) (hs : s*s=1) (ha : s*a*s= -a) (k : ℕ) :
    s*a^k*s=(-a)^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    calc
      s*a^(k+1)*s = (s*a^k*s)*(s*a*s) := by
        rw [pow_succ]
        simp only [mul_assoc, ← mul_assoc s s, hs, one_mul]
      _ = (-a)^(k+1) := by rw [ih, ha, pow_succ]

-- Independent concrete tensor witness. The same generator is checked locally.
def W11_N : Matrix (Fin 4) (Fin 4) ℤ := !![32,-24,-40,0;
  20,-16,-24,0;
  12,-8,-16,0;
  0,0,0,0]
def W11_A : W11_Mat12 :=
  fun i j => W11_N ⟨i.val/3, by omega⟩ ⟨j.val/3, by omega⟩ *
    W11_D ⟨i.val%3, by omega⟩ ⟨j.val%3, by omega⟩
def W11_J : W11_Mat12 := !![1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,0,0,0,0;
  0,1,0,0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,0,0,0,0,1,0]
private def W11_A_explicit : W11_Mat12 := !![0,32,-32,0,-24,24,0,-40,40,0,0,0;
  -32,0,32,24,0,-24,40,0,-40,0,0,0;
  32,-32,0,-24,24,0,-40,40,0,0,0,0;
  0,20,-20,0,-16,16,0,-24,24,0,0,0;
  -20,0,20,16,0,-16,24,0,-24,0,0,0;
  20,-20,0,-16,16,0,-24,24,0,0,0,0;
  0,12,-12,0,-8,8,0,-16,16,0,0,0;
  -12,0,12,8,0,-8,16,0,-16,0,0,0;
  12,-12,0,-8,8,0,-16,16,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]
private def W11_A_square : W11_Mat12 := !![-128,64,64,128,-64,-64,128,-64,-64,0,0,0;
  64,-128,64,-64,128,-64,-64,128,-64,0,0,0;
  64,64,-128,-64,-64,128,-64,-64,128,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_tensor_certificate :
    W11_J*W11_J=1 ∧ W11_J*W11_A*W11_J= -W11_A ∧
    W11_A*W11_A ≠ 0 ∧ W11_A*W11_A*W11_A=0 := by
  have he : W11_A=W11_A_explicit := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A,W11_A_explicit,W11_N,W11_D,W11_T_entries,Matrix.transpose_apply]
  have h2 : W11_A_explicit*W11_A_explicit=W11_A_square := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A_explicit,W11_A_square,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]
  · have hh : W11_J*W11_A_explicit*W11_J= -W11_A_explicit := by
      decide
    exact hh
  · rw [h2]
    decide
  · rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A_square,W11_A_explicit,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

theorem W11_tensor_even :
    W11_J*W11_A^2*W11_J=W11_A^2 := by
  have h := involution_power_transport W11_J W11_A
    W11_tensor_certificate.1 W11_tensor_certificate.2.1 2
  simpa only [neg_sq] using h

-- M: optional bridge; W11 checks its generator without invoking W4.
theorem Meta_W4_W11_generator : W11_N=W4_N := by decide

end W11
#print axioms W11_phase_certificate
#print axioms involution_power_transport
#print axioms W11_tensor_certificate
#print axioms W11_tensor_even
#print axioms Meta_W4_W11_generator

end TASA
