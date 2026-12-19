import TASA.GenezeII.Algebra
import Mathlib

/-! G.11–G.12: the full original Pell tick, its dyadic return,
four-channel phase readout and rational rotation operator. -/
namespace TASA.GenezeII.Phase
open TASA.GenezeII

def state : ℕ → Pair
  | 0 => (1,0)
  | n+1 => GenesisRoot.step (state n)

def p (n : ℕ) : ℤ := (state n).1
def q (n : ℕ) : ℤ := (state n).2

theorem p_step (n : ℕ) : p (n+1)=p n+2*q n := rfl
theorem q_step (n : ℕ) : q (n+1)=p n+q n := rfl

theorem norm_tick (n : ℕ) : GenesisRoot.phase (state n)=(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state, GenesisRoot.phase_transport, ih, pow_succ]
    ring

theorem norm_coordinates (n : ℕ) : p n^2-2*q n^2=(-1:ℤ)^n := by
  simpa only [GenesisRoot.phase_explicit,p,q] using norm_tick n

theorem p_odd (n : ℕ) : p n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [p_step]
    omega

theorem p_two (n : ℕ) : p (n+2)=3*p n+4*q n := by
  rw [p_step (n+1),p_step n,q_step n]
  ring

theorem q_two (n : ℕ) : q (n+2)=2*p n+3*q n := by
  rw [q_step (n+1),p_step n,q_step n]
  ring

theorem p_ladder (n : ℕ) : p (n+4)=6*p (n+2)-p n := by
  change p ((n+2)+2)=_
  rw [p_two (n+2),p_two n,q_two n]
  ring

theorem q_ladder (n : ℕ) : q (n+4)=6*q (n+2)-q n := by
  change q ((n+2)+2)=_
  rw [q_two (n+2),p_two n,q_two n]
  ring

theorem four_scalar_ladders (n : ℕ) :
    p (2*(n+2))=6*p (2*(n+1))-p (2*n) ∧
    p (2*(n+2)+1)=6*p (2*(n+1)+1)-p (2*n+1) ∧
    q (2*(n+2))=6*q (2*(n+1))-q (2*n) ∧
    q (2*(n+2)+1)=6*q (2*(n+1)+1)-q (2*n+1) := by
  have h1 : 2*(n+1)=2*n+2 := by omega
  have h2 : 2*(n+2)=2*n+4 := by omega
  have h3 : 2*(n+1)+1=(2*n+1)+2 := by omega
  have h4 : 2*(n+2)+1=(2*n+1)+4 := by omega
  exact ⟨by rw [h2,h1]; exact p_ladder (2*n),
    by rw [h4,h3]; exact p_ladder (2*n+1),
    by rw [h2,h1]; exact q_ladder (2*n),
    by rw [h4,h3]; exact q_ladder (2*n+1)⟩

attribute [-instance] Int.instNormedCommRing in
theorem pair_add (n m : ℕ) :
    p (n+m)=p n*p m+2*q n*q m ∧
    q (n+m)=q n*p m+p n*q m := by
  induction m with
  | zero =>
    simp [p,q,state]
  | succ m ih =>
    change p ((n+m)+1)=_ ∧ q ((n+m)+1)=_
    rw [p_step (n+m),q_step (n+m),ih.1,ih.2,p_step m,q_step m]
    constructor <;> ring

theorem determinant_adjacent (n : ℕ) :
    p n*q (n+1)-q n*p (n+1)=(-1:ℤ)^n := by
  rw [p_step,q_step]
  calc
    _ = p n^2-2*q n^2 := by ring
    _ = _ := norm_coordinates n

theorem phase_period_four (n : ℕ) :
    p (n+4)%4=p n%4 ∧ q (n+4)%4=q n%4 := by
  change p ((n+2)+2)%4=_ ∧ q ((n+2)+2)%4=_
  rw [p_two (n+2),q_two (n+2),p_two n,q_two n]
  constructor <;> omega

theorem phase_four_blocks (m r : ℕ) :
    p (4*m+r)%4=p r%4 ∧ q (4*m+r)%4=q r%4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4*(m+1)+r=4*m+r+4 by omega]
    exact ⟨(phase_period_four (4*m+r)).1.trans ih.1,
      (phase_period_four (4*m+r)).2.trans ih.2⟩

attribute [-instance] Int.instNormedCommRing in
theorem phase_four_table (m : ℕ) :
    (p (4*m)%4=1 ∧ q (4*m)%4=0) ∧
    (p (4*m+1)%4=1 ∧ q (4*m+1)%4=1) ∧
    (p (4*m+2)%4=3 ∧ q (4*m+2)%4=2) ∧
    (p (4*m+3)%4=3 ∧ q (4*m+3)%4=1) := by
  have h0 := phase_four_blocks m 0
  have h1 := phase_four_blocks m 1
  have h2 := phase_four_blocks m 2
  have h3 := phase_four_blocks m 3
  norm_num [p,q,state,GenesisRoot.step,GenesisRoot.G_A] at h0 h1 h2 h3 ⊢
  exact ⟨h0,h1,h2,h3⟩

-- The two-step ladder is the original frozen P-orbit, not a second generator.
theorem frozen_ladder (n : ℕ) :
    p (2*n)=MPH_x n ∧ q (2*n)=MPH_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,p_two,q_two,
      (MPH_step n).1,(MPH_step n).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

-- Exact 2-adic coefficient: the lower entry has precisely the stated valuation.
attribute [-instance] Int.instNormedCommRing in
theorem dyadic_coeff_succ (m : ℕ) :
    ∃ a b : ℤ, p (2^(m+1))=1+(2:ℤ)^(m+1)*a ∧
      q (2^(m+1))=(2:ℤ)^(m+1)*b ∧ b%2=1 := by
  induction m with
  | zero =>
    refine ⟨1,1,?_⟩
    decide
  | succ m ih =>
    obtain ⟨a,b,hp,hq,hb⟩ := ih
    have he : (2:ℕ)^(m+1)+(2:ℕ)^(m+1)=2^(m+2) := by
      rw [pow_succ 2 (m+1)]
      ring
    have hn : p (2^(m+1))^2-2*q (2^(m+1))^2=1 := by
      rw [norm_coordinates,pow_succ (2:ℕ) m,mul_comm (2^m) 2,pow_mul]
      norm_num
    have hpa : p (2^(m+1)+2^(m+1))=1+4*q (2^(m+1))^2 := by
      rw [(pair_add (2^(m+1)) (2^(m+1))).1]
      nlinarith only [hn]
    refine ⟨2*(2:ℤ)^(m+1)*b^2,p (2^(m+1))*b,?_,?_,?_⟩
    · change p (2^(m+2))=_
      rw [← he,hpa,hq,pow_succ (2:ℤ) (m+1)]
      ring
    · change q (2^(m+2))=_
      rw [← he,(pair_add (2^(m+1)) (2^(m+1))).2]
      conv_lhs => rw [hq]
      rw [pow_succ (2:ℤ) (m+1)]
      ring
    · rw [Int.mul_emod,p_odd,hb]
      decide

theorem dyadic_coeff (m : ℕ) :
    ∃ a b : ℤ, p (2^m)=1+(2:ℤ)^m*a ∧
      q (2^m)=(2:ℤ)^m*b ∧ b%2=1 := by
  cases m with
  | zero => exact ⟨0,1,by decide⟩
  | succ m => exact dyadic_coeff_succ m

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem dyadic_q_not_next (m : ℕ) : ¬ (2:ℤ)^(m+1) ∣ q (2^m) := by
  obtain ⟨a,b,_,hb,hodd⟩ := dyadic_coeff m
  rintro ⟨c,hc⟩
  rw [hb,pow_succ] at hc
  have hz : (2:ℤ)^m*(b-2*c)=0 := by linear_combination hc
  have he := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  omega

def tickMat (M : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod M) := !![1,2;1,1]

theorem tick_power (M n : ℕ) :
    tickMat M ^ n =
      !![(p n : ZMod M),2*(q n : ZMod M);(q n : ZMod M),(p n : ZMod M)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p,q,state,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih,p_step,q_step]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tickMat,Matrix.mul_apply,Fin.sum_univ_succ,Int.cast_add,Int.cast_mul] <;> ring

theorem dyadic_tick_return (m : ℕ) : tickMat (2^m) ^ (2^m) = 1 := by
  obtain ⟨a,b,ha,hb,_⟩ := dyadic_coeff m
  have h1 : ((2^m:ℕ):ℤ) ∣ p (2^m)-1 := by
    refine ⟨a,?_⟩
    push_cast
    rw [ha]
    ring
  have h2 : ((2^m:ℕ):ℤ) ∣ q (2^m) := by
    refine ⟨b,?_⟩
    push_cast
    exact hb
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd (p (2^m)-1) (2^m)).mpr h1
  push_cast at hx
  have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd (q (2^m)) (2^m)).mpr h2
  rw [tick_power]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,sub_eq_zero.mp hx,hy]

theorem dyadic_tick_half (m : ℕ) : tickMat (2^(m+1)) ^ (2^m) ≠ 1 := by
  intro h
  rw [tick_power] at h
  have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod (2^(m+1))) => A 1 0) h
  simp [Matrix.one_apply] at hy
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q (2^m)) (2^(m+1))).mp hy
  push_cast at hd
  exact dyadic_q_not_next m hd

theorem dyadic_exact_order (m : ℕ) : orderOf (tickMat (2^m))=2^m := by
  cases m with
  | zero =>
    have hd := orderOf_dvd_of_pow_eq_one (dyadic_tick_return 0)
    have h : orderOf (tickMat 1) ∣ 1 := by simpa using hd
    simpa using Nat.dvd_one.mp h
  | succ m =>
    have hd := orderOf_dvd_of_pow_eq_one (dyadic_tick_return (m+1))
    obtain ⟨e,he,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    by_contra hn
    have hexp_le : e ≤ m := by
      by_contra hh
      have heq : e=m+1 := by omega
      exact hn (by simpa [heq] using ho)
    have hdiv : orderOf (tickMat (2^(m+1))) ∣ 2^m := by
      rw [ho]
      exact pow_dvd_pow _ hexp_le
    obtain ⟨t,ht⟩ := hdiv
    apply dyadic_tick_half m
    rw [ht,pow_mul,pow_orderOf_eq_one,one_pow]

-- G.12: four-channel phase coordinates. No analytic zeros are assumed.
abbrev Quad (R : Type) := R × R × R × R

def shift (v : Quad ℤ) : Quad ℤ := (v.2.1,v.2.2.1,v.2.2.2,v.1)
def readFour (v : Quad ℤ) : Quad ℤ :=
  (v.1+v.2.1+v.2.2.1+v.2.2.2,
   v.1-v.2.1+v.2.2.1-v.2.2.2,
   v.1-v.2.2.1,v.2.1-v.2.2.2)

def phaseShift (v : Quad ℤ) : Quad ℤ := (v.1,-v.2.1,v.2.2.2,-v.2.2.1)

theorem read_shift (v : Quad ℤ) : readFour (shift v)=phaseShift (readFour v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [readFour,shift,phaseShift]
  all_goals ring

def decodeFour (v : Quad ℤ) : Quad ℤ :=
  (v.1+v.2.1+2*v.2.2.1,v.1-v.2.1+2*v.2.2.2,
   v.1+v.2.1-2*v.2.2.1,v.1-v.2.1-2*v.2.2.2)

theorem read_inverse_four (v : Quad ℤ) :
    decodeFour (readFour v)=(4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [decodeFour,readFour]
  all_goals ring

attribute [-instance] Int.instNormedCommRing in
theorem phase_shift_square (v : Quad ℤ) :
    phaseShift (phaseShift v)=(v.1,v.2.1,-v.2.2.1,-v.2.2.2) := by
  simp [phaseShift]

attribute [-instance] Int.instNormedCommRing in
theorem phase_shift_fourth (v : Quad ℤ) :
    phaseShift (phaseShift (phaseShift (phaseShift v)))=v := by
  simp [phaseShift]

-- Matrix coordinates (a,b,c,d), left multiplication by H/2,
-- right multiplication by J, and exact rational energy.
def mix (v : Quad ℚ) : Quad ℚ :=
  ((v.1+v.2.2.1)/2,(v.2.1+v.2.2.2)/2,
   (v.1-v.2.2.1)/2,(v.2.1-v.2.2.2)/2)
def rightJ (v : Quad ℚ) : Quad ℚ := (-v.2.1,v.1,-v.2.2.2,v.2.2.1)
def scale (c : ℚ) (v : Quad ℚ) : Quad ℚ :=
  (c*v.1,c*v.2.1,c*v.2.2.1,c*v.2.2.2)
def energy (v : Quad ℚ) : ℚ := v.1^2+v.2.1^2+v.2.2.1^2+v.2.2.2^2

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_square (v : Quad ℚ) : mix (mix v)=scale (1/2) v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [mix,scale]
  all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rightJ_square (v : Quad ℚ) : rightJ (rightJ v)=scale (-1) v := by
  simp [rightJ,scale]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_commutes_rightJ (v : Quad ℚ) : mix (rightJ v)=rightJ (mix v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [mix,rightJ]
  all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_energy (v : Quad ℚ) : energy (mix v)=energy v/2 := by
  unfold mix energy
  dsimp
  ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rightJ_energy (v : Quad ℚ) : energy (rightJ v)=energy v := by
  unfold rightJ energy
  dsimp
  ring

def rightPhase (k : ℕ) (v : Quad ℚ) : Quad ℚ :=
  if k%4=0 then v else if k%4=1 then rightJ v
  else if k%4=2 then rightJ (rightJ v) else rightJ (rightJ (rightJ v))

def G (k : ℕ) (v : Quad ℚ) : Quad ℚ := rightPhase k (mix v)

theorem G_energy (k : ℕ) (v : Quad ℚ) : energy (G k v)=energy v/2 := by
  unfold G rightPhase
  split_ifs <;> simp only [rightJ_energy,mix_energy]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem G_square (k : ℕ) (v : Quad ℚ) :
    G k (G k v)=scale (if k%2=0 then 1/2 else -1/2) v := by
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h | h | h | h
  · have hh : k%2=0 := by omega
    simpa [G,rightPhase,h,hh] using mix_square v
  · have hh : k%2≠0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring
  · have hh : k%2=0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring
  · have hh : k%2≠0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem G_fourth (k : ℕ) (v : Quad ℚ) :
    G k (G k (G k (G k v)))=scale (1/4) v := by
  rw [G_square k (G k (G k v)),G_square k v]
  by_cases h : k%2=0
  · rw [if_pos h]
    simp only [scale]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals ring
  · rw [if_neg h]
    simp only [scale]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals ring

def iterG (k : ℕ) : ℕ → Quad ℚ → Quad ℚ
  | 0,v => v
  | n+1,v => G k (iterG k n v)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem iter_energy (k n : ℕ) (v : Quad ℚ) :
    energy (iterG k n v)=energy v/(2:ℚ)^n := by
  induction n with
  | zero => simp [iterG]
  | succ n ih =>
    rw [iterG,G_energy,ih,pow_succ]
    ring

end TASA.GenezeII.Phase

#print axioms TASA.GenezeII.Phase.p_step
#print axioms TASA.GenezeII.Phase.q_step
#print axioms TASA.GenezeII.Phase.norm_tick
#print axioms TASA.GenezeII.Phase.norm_coordinates
#print axioms TASA.GenezeII.Phase.p_odd
#print axioms TASA.GenezeII.Phase.p_two
#print axioms TASA.GenezeII.Phase.q_two
#print axioms TASA.GenezeII.Phase.p_ladder
#print axioms TASA.GenezeII.Phase.q_ladder
#print axioms TASA.GenezeII.Phase.four_scalar_ladders
#print axioms TASA.GenezeII.Phase.pair_add
#print axioms TASA.GenezeII.Phase.determinant_adjacent
#print axioms TASA.GenezeII.Phase.phase_period_four
#print axioms TASA.GenezeII.Phase.phase_four_blocks
#print axioms TASA.GenezeII.Phase.phase_four_table
#print axioms TASA.GenezeII.Phase.frozen_ladder
#print axioms TASA.GenezeII.Phase.dyadic_coeff_succ
#print axioms TASA.GenezeII.Phase.dyadic_coeff
#print axioms TASA.GenezeII.Phase.dyadic_q_not_next
#print axioms TASA.GenezeII.Phase.tick_power
#print axioms TASA.GenezeII.Phase.dyadic_tick_return
#print axioms TASA.GenezeII.Phase.dyadic_tick_half
#print axioms TASA.GenezeII.Phase.dyadic_exact_order
#print axioms TASA.GenezeII.Phase.read_shift
#print axioms TASA.GenezeII.Phase.read_inverse_four
#print axioms TASA.GenezeII.Phase.phase_shift_square
#print axioms TASA.GenezeII.Phase.phase_shift_fourth
#print axioms TASA.GenezeII.Phase.mix_square
#print axioms TASA.GenezeII.Phase.rightJ_square
#print axioms TASA.GenezeII.Phase.mix_commutes_rightJ
#print axioms TASA.GenezeII.Phase.mix_energy
#print axioms TASA.GenezeII.Phase.rightJ_energy
#print axioms TASA.GenezeII.Phase.G_energy
#print axioms TASA.GenezeII.Phase.G_square
#print axioms TASA.GenezeII.Phase.G_fourth
#print axioms TASA.GenezeII.Phase.iter_energy
