import TASA.W10Rank
import TASA.W11

namespace TASA

-- The imported split-factor lemma is general; no W10 witness conclusion is used.
abbrev W11_Mat12Q := Matrix (Fin 12) (Fin 12) ℚ
def W11_AQ : W11_Mat12Q := W11_A.map (fun x : ℤ => (x : ℚ))
private def W11_Q1 : W11_Mat12Q := !![0,32,-32,0,-24,24,0,-40,40,0,0,0;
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
private def W11_Q2 : W11_Mat12Q := !![-128,64,64,128,-64,-64,128,-64,-64,0,0,0;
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

set_option maxHeartbeats 0 in
theorem W11_rational_transport : W11_AQ = W11_Q1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_AQ,W11_A,W11_Q1,W11_N,W11_D,W11_T,W11_shift,Matrix.transpose_apply,Matrix.map_apply]

set_option maxHeartbeats 0 in
private theorem W11_Q_square : W11_Q1*W11_Q1=W11_Q2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_Q1,W11_Q2,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_rank1 :
    Module.finrank ℚ (LinearMap.range (W11_AQ^1).mulVecLin) = 4 := by
  rw [W11_rational_transport, pow_one]
  let B : Matrix (Fin 12) (Fin 4) ℚ := !![0,32,0,-24;
  -32,0,24,0;
  32,-32,-24,24;
  0,20,0,-16;
  -20,0,16,0;
  20,-20,-16,16;
  0,12,0,-8;
  -12,0,8,0;
  12,-12,-8,8;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0]
  let C : Matrix (Fin 4) (Fin 12) ℚ := !![1,0,-1,0,0,0,-2,0,2,0,0,0;
  0,1,-1,0,0,0,0,-2,2,0,0,0;
  0,0,0,1,0,-1,-1,0,1,0,0,0;
  0,0,0,0,1,-1,0,-1,1,0,0,0]
  let L : Matrix (Fin 4) (Fin 12) ℚ := !![0,(-1/2),0,0,(3/4),0,0,0,0,0,0,0;
  (1/2),0,0,(-3/4),0,0,0,0,0,0,0,0;
  0,(-5/8),0,0,1,0,0,0,0,0,0,0;
  (5/8),0,0,-1,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 12) (Fin 4) ℚ := !![1,0,0,0;
  0,1,0,0;
  0,0,0,0;
  0,0,1,0;
  0,0,0,1;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0]
  apply rank_of_split_factor W11_Q1 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W11_Q1,B,C,L,R,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_rank2 :
    Module.finrank ℚ (LinearMap.range (W11_AQ^2).mulVecLin) = 2 := by
  rw [W11_rational_transport, pow_two, W11_Q_square]
  let B : Matrix (Fin 12) (Fin 2) ℚ := !![-128,64;
  64,-128;
  64,64;
  -64,32;
  32,-64;
  32,32;
  -64,32;
  32,-64;
  32,32;
  0,0;
  0,0;
  0,0]
  let C : Matrix (Fin 2) (Fin 12) ℚ := !![1,0,-1,-1,0,1,-1,0,1,0,0,0;
  0,1,-1,0,-1,1,0,-1,1,0,0,0]
  let L : Matrix (Fin 2) (Fin 12) ℚ := !![(-1/96),(-1/192),0,0,0,0,0,0,0,0,0,0;
  (-1/192),(-1/96),0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 12) (Fin 2) ℚ := !![1,0;
  0,1;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  apply rank_of_split_factor W11_Q2 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W11_Q2,B,C,L,R,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

set_option maxHeartbeats 0 in
theorem W11_rank_filtration :
    Module.finrank ℚ (LinearMap.range (W11_AQ^1).mulVecLin) = 4 ∧
    Module.finrank ℚ (LinearMap.range (W11_AQ^2).mulVecLin) = 2 ∧
    W11_AQ^3 = 0 := by
  refine ⟨W11_rank1,W11_rank2,?_⟩
  rw [W11_rational_transport,pow_succ,pow_two,W11_Q_square]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_Q1,W11_Q2,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

#print axioms W11_rational_transport
#print axioms W11_rank_filtration
end TASA
