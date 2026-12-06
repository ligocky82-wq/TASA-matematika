import TASA.Core

namespace TASA

section W10Rank
-- R: reusable rank certificate; witnesses may use this independently.
theorem rank_of_split_factor {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ)
    (C L : Matrix (Fin r) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin r) ℚ)
    (hA : A = B*C) (hL : L*B=1) (hR : C*R=1) :
    Module.finrank ℚ (LinearMap.range A.mulVecLin) = r := by
  have hl : L.mulVecLin.comp B.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hL, Matrix.mulVecLin_one]
  have hr : C.mulVecLin.comp R.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hR, Matrix.mulVecLin_one]
  have hleft (x : Fin r → ℚ) : L.mulVecLin (B.mulVecLin x) = x :=
    congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) => f x) hl
  have hright (x : Fin r → ℚ) : C.mulVecLin (R.mulVecLin x) = x :=
    congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) => f x) hr
  have hi : Function.Injective B.mulVecLin := by
    intro x y h
    calc
      x = L.mulVecLin (B.mulVecLin x) := (hleft x).symm
      _ = L.mulVecLin (B.mulVecLin y) := congrArg L.mulVecLin h
      _ = y := hleft y
  have he : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
    rw [hA, Matrix.mulVecLin_mul]
    ext y
    change (∃ x, B.mulVecLin (C.mulVecLin x) = y) ↔ (∃ z, B.mulVecLin z = y)
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨C.mulVecLin x,hx⟩
    · rintro ⟨z,hz⟩
      exact ⟨R.mulVecLin z, by rw [hright, hz]⟩
  rw [he, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]

abbrev Mat16Q := Matrix (Fin 16) (Fin 16) ℚ

-- Row-major coordinates of the commutator with the (3,1) Jordan generator.
def W10_flat (a : Mat4Q) : Fin 16 → ℚ :=
  fun i => a ⟨i.val/4, by omega⟩ ⟨i.val%4, by omega⟩

def W10_Jad : Mat16Q := !![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  -1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
  0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 0 in
theorem W10_Jad_action (a : Mat4Q) :
    Matrix.mulVec W10_Jad (W10_flat a) = W10_flat (W10_ad W4_Jordan a) := by
  funext i
  have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := by decide
  fin_cases i <;> norm_num [W10_Jad, W10_flat, W10_ad, W4_Jordan,
    Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> (try rw [h2]) <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank1 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^1).mulVecLin) = 10 := by
  rw [pow_one]
  let B : Matrix (Fin 16) (Fin 10) ℚ := !![0,0,1,0,0,0,0,0,0,0;
  -1,0,0,1,0,0,0,0,0,0;
  0,-1,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0;
  0,0,-1,0,0,0,1,0,0,0;
  0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,-1,0,0,0,0;
  0,0,0,0,0,0,-1,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-1,0;
  0,0,0,0,0,0,0,0,0,-1;
  0,0,0,0,0,0,0,0,0,0]
  let C : Matrix (Fin 10) (Fin 16) ℚ := !![1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0;
  0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  let L : Matrix (Fin 10) (Fin 16) ℚ := !![0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  let R : Matrix (Fin 16) (Fin 10) ℚ := !![1,0,0,0,0,0,0,0,0,0;
  0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0]
  apply rank_of_split_factor W10_Jad B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_Jad, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP2 : Mat16Q := !![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0,0;
  1,0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,-2,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power2 : W10_Jad^2 = W10_JadP2 := by
  rw [pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank2 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^2).mulVecLin) = 6 := by
  rw [W10_Jad_power2]
  let B : Matrix (Fin 16) (Fin 6) ℚ := !![0,0,1,0,0,0;
  0,-2,0,1,0,0;
  1,0,0,0,0,0;
  0,0,0,0,1,0;
  0,0,0,0,0,0;
  0,0,-2,0,0,0;
  0,1,0,-2,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,1,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,1;
  0,0,0,0,0,0]
  let C : Matrix (Fin 6) (Fin 16) ℚ := !![1,0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
  let L : Matrix (Fin 6) (Fin 16) ℚ := !![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-2/3),0,0,0,0,(-1/3),0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-1/3),0,0,0,0,(-2/3),0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
  let R : Matrix (Fin 16) (Fin 6) ℚ := !![1,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,1,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,1,0,0,0;
  0,0,0,1,0,0;
  0,0,0,0,0,0;
  0,0,0,0,1,0;
  0,0,0,0,0,1;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0]
  apply rank_of_split_factor W10_JadP2 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP2, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP3 : Mat16Q := !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-3,0,0,0,0,0,0,0;
  0,0,0,0,3,0,0,0,0,-3,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power3 : W10_Jad^3 = W10_JadP3 := by
  rw [pow_succ, W10_Jad_power2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank3 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^3).mulVecLin) = 2 := by
  rw [W10_Jad_power3]
  let B : Matrix (Fin 16) (Fin 2) ℚ := !![0,0;
  0,-3;
  3,0;
  0,0;
  0,0;
  0,0;
  0,3;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  let C : Matrix (Fin 2) (Fin 16) ℚ := !![0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let L : Matrix (Fin 2) (Fin 16) ℚ := !![0,0,(1/3),0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-1/3),0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 16) (Fin 2) ℚ := !![0,0;
  0,0;
  0,0;
  0,0;
  1,0;
  0,0;
  0,0;
  0,0;
  0,1;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  apply rank_of_split_factor W10_JadP3 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP3, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP4 : Mat16Q := !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power4 : W10_Jad^4 = W10_JadP4 := by
  rw [pow_succ, W10_Jad_power3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, W10_JadP4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank4 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^4).mulVecLin) = 1 := by
  rw [W10_Jad_power4]
  let B : Matrix (Fin 16) (Fin 1) ℚ := !![0;
  0;
  6;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0]
  let C : Matrix (Fin 1) (Fin 16) ℚ := !![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let L : Matrix (Fin 1) (Fin 16) ℚ := !![0,0,(1/6),0,0,0,0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 16) (Fin 1) ℚ := !![0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  1;
  0;
  0;
  0;
  0;
  0;
  0;
  0]
  apply rank_of_split_factor W10_JadP4 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP4, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W10_Jad_filtration :
    Module.finrank ℚ (LinearMap.range (W10_Jad^1).mulVecLin) = 10 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^2).mulVecLin) = 6 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^3).mulVecLin) = 2 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^4).mulVecLin) = 1 ∧
    W10_Jad^5 = 0 := by
  refine ⟨W10_Jad_rank1,W10_Jad_rank2,W10_Jad_rank3,W10_Jad_rank4,?_⟩
  rw [pow_succ, W10_Jad_power4]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, W10_JadP4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

-- M: conjugation transports the Jordan inner derivation to the Pell generator.
theorem Meta_W4_W10_conjugacy (a : Mat4Q) :
    W4_basisInv * W10_ad W4_NQ a * W4_basis =
    W10_ad W4_Jordan (W4_basisInv * a * W4_basis) := by
  have h := W4_basis_inverse.1
  have hj := W4_jordan_conjugacy
  unfold W10_ad
  calc
    W4_basisInv * (W4_NQ*a-a*W4_NQ) * W4_basis =
      (W4_basisInv*W4_NQ*W4_basis)*(W4_basisInv*a*W4_basis) -
      (W4_basisInv*a*W4_basis)*(W4_basisInv*W4_NQ*W4_basis) := by
        simp only [sub_mul, mul_sub]
        congr 1 <;>
          simp only [mul_assoc, ← mul_assoc W4_basis W4_basisInv, h, one_mul]
    _ = _ := by rw [hj]

end W10Rank
#print axioms rank_of_split_factor
#print axioms W10_Jad_action
#print axioms W10_Jad_filtration
#print axioms Meta_W4_W10_conjugacy


end TASA
