import TASA.GenezeII.Phase
import Mathlib

/-! G.17–G.19. Polarization of the original Pell tick and exact
separation in the norm coordinate versus the rational ratio coordinate.
No floating point calculations are used. -/
namespace TASA.GenezeII.Polarization
open TASA.GenezeII.Phase

def norm (n : ℕ) : ℤ := p n^2-2*q n^2

theorem norm_even (n : ℕ) : norm (2*n)=1 := by
  rw [norm,norm_coordinates,pow_mul]
  norm_num

attribute [-instance] Int.instNormedCommRing in
theorem norm_odd (n : ℕ) : norm (2*n+1)= -1 := by
  rw [norm,norm_coordinates,pow_succ,pow_mul]
  norm_num

theorem norm_classes (n : ℕ) : norm n=1 ∨ norm n= -1 := by
  have h : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases h with h | h
  · left
    calc
      norm n = norm (2*(n/2)) := congrArg norm h
      _ = 1 := norm_even _
  · right
    calc
      norm n = norm (2*(n/2)+1) := congrArg norm h
      _ = -1 := norm_odd _

theorem norm_flip (n : ℕ) : norm (n+1)= -norm n := by
  rw [norm,norm_coordinates,norm,norm_coordinates,pow_succ]
  ring

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem norm_nonzero (n : ℕ) : norm n≠0 := by
  rw [norm,norm_coordinates]
  exact pow_ne_zero _ (by norm_num)

theorem norm_separation (n m : ℕ) :
    norm (2*n)-norm (2*m+1)=2 := by
  rw [norm_even,norm_odd]
  norm_num

theorem denominator_parity (n : ℕ) : q n%2=(n:ℤ)%2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [q_step]
    have hp := p_odd n
    omega

attribute [-instance] Int.instNormedCommRing in
theorem p_four_tick_ladder (n : ℕ) : p (n+8)=34*p (n+4)-p n := by
  have h0 := p_ladder n
  have h1 := p_ladder (n+2)
  have h2 := p_ladder (n+4)
  change p (n+6)=6*p (n+4)-p (n+2) at h1
  change p (n+8)=6*p (n+6)-p (n+4) at h2
  linarith only [h0,h1,h2]

attribute [-instance] Int.instNormedCommRing in
theorem q_four_tick_ladder (n : ℕ) : q (n+8)=34*q (n+4)-q n := by
  have h0 := q_ladder n
  have h1 := q_ladder (n+2)
  have h2 := q_ladder (n+4)
  change q (n+6)=6*q (n+4)-q (n+2) at h1
  change q (n+8)=6*q (n+6)-q (n+4) at h2
  linarith only [h0,h1,h2]

-- The four state branches are subsequences of the same original tick.
theorem four_state_ladder (m r : ℕ) :
    p (4*(m+2)+r)=34*p (4*(m+1)+r)-p (4*m+r) ∧
    q (4*(m+2)+r)=34*q (4*(m+1)+r)-q (4*m+r) := by
  have h1 : 4*(m+1)+r=(4*m+r)+4 := by omega
  have h2 : 4*(m+2)+r=(4*m+r)+8 := by omega
  rw [h1,h2]
  exact ⟨p_four_tick_ladder _,q_four_tick_ladder _⟩

theorem phase_polarity_table (m : ℕ) :
    (norm (4*m)=1 ∧ p (4*m)%4=1 ∧ q (4*m)%4=0) ∧
    (norm (4*m+1)= -1 ∧ p (4*m+1)%4=1 ∧ q (4*m+1)%4=1) ∧
    (norm (4*m+2)=1 ∧ p (4*m+2)%4=3 ∧ q (4*m+2)%4=2) ∧
    (norm (4*m+3)= -1 ∧ p (4*m+3)%4=3 ∧ q (4*m+3)%4=1) := by
  obtain ⟨h0,h1,h2,h3⟩ := phase_four_table m
  have e0 : 4*m=2*(2*m) := by omega
  have e1 : 4*m+1=2*(2*m)+1 := by omega
  have e2 : 4*m+2=2*(2*m+1) := by omega
  have e3 : 4*m+3=2*(2*m+1)+1 := by omega
  exact ⟨⟨by rw [e0]; exact norm_even _,h0⟩,
    ⟨by rw [e1]; exact norm_odd _,h1⟩,
    ⟨by rw [e2]; exact norm_even _,h2⟩,
    ⟨by rw [e3]; exact norm_odd _,h3⟩⟩

-- The zero-norm cone has no nonzero integral point.
-- Pure integer descent by halving both even coordinates.
attribute [-instance] Int.instNormedCommRing in
theorem separator_only_origin (a b : ℤ) (h : a^2-2*b^2=0) :
    a=0 ∧ b=0 := by
  have aux : ∀ N : ℕ, ∀ x y : ℤ, y.natAbs=N →
      x^2=2*y^2 → x=0 ∧ y=0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x y hy he
      by_cases hz : y=0
      · subst y
        exact ⟨by nlinarith only [he],rfl⟩
      · have even_sq (u v : ℤ) (hu : u^2=2*v) : u%2=0 := by
          by_contra hn
          have ho : u%2=1 := by omega
          have hm : u^2%2=1 := by
            rw [pow_two,Int.mul_emod,ho]
            decide
          rw [hu] at hm
          omega
        have hx := even_sq x (y^2) he
        have hx2 : x=2*(x/2) := by omega
        have hyEq : y^2=2*(x/2)^2 := by
          have he' : (2*(x/2))^2=2*y^2 := by
            calc
              _ = x^2 := congrArg (fun z : ℤ => z^2) hx2.symm
              _ = _ := he
          nlinarith only [he']
        have hy2 := even_sq y ((x/2)^2) hyEq
        have hyDiv : y=2*(y/2) := by omega
        have hsmall : (y/2).natAbs < N := by
          have habs := congrArg Int.natAbs hyDiv
          rw [Int.natAbs_mul] at habs
          norm_num at habs
          have hpos : 0 < (y/2).natAbs := by
            by_contra hn
            have hz0 : (y/2).natAbs=0 := by omega
            have hz1 : y/2=0 := Int.natAbs_eq_zero.mp hz0
            exact hz (by calc
              y = 2*(y/2) := hyDiv
              _ = 0 := by rw [hz1,mul_zero])
          omega
        have hhalf : (x/2)^2=2*(y/2)^2 := by
          have he' : (2*(y/2))^2=2*(x/2)^2 := by
            calc
              _ = y^2 := congrArg (fun z : ℤ => z^2) hyDiv.symm
              _ = _ := hyEq
          nlinarith only [he']
        obtain ⟨_,hzero⟩ := ih (y/2).natAbs hsmall (x/2) (y/2) rfl hhalf
        exact False.elim (hz (by calc
          y = 2*(y/2) := hyDiv
          _ = 0 := by rw [hzero,mul_zero]))
  exact aux b.natAbs a b rfl (by linarith only [h])

theorem positive_state (n : ℕ) : 0<p n ∧ 0≤q n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [p_step,q_step]
    omega

theorem denominator_growth (n : ℕ) : q n<q (n+1) := by
  rw [q_step]
  have h := (positive_state n).1
  omega

theorem denominator_bound (n : ℕ) : (n:ℤ)≤q n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := denominator_growth n
    omega

theorem denominator_positive (n : ℕ) (hn : 0<n) : 0<q n := by
  have h := denominator_bound n
  omega

def ratio (n : ℕ) : ℚ := (p n:ℚ)/(q n:ℚ)

def gap (n : ℕ) : ℚ := 1/((q n:ℚ)*(q (n+1):ℚ))

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem signed_adjacent_gap (n : ℕ) (hn : 0<n) :
    ratio n-ratio (n+1)=(-1:ℚ)^n/((q n:ℚ)*(q (n+1):ℚ)) := by
  have h0 : (q n:ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive n hn))
  have h1 : (q (n+1):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (n+1) (by omega)))
  have he : (p n:ℚ)*(q (n+1):ℚ)-(q n:ℚ)*(p (n+1):ℚ)=(-1:ℚ)^n := by
    exact_mod_cast determinant_adjacent n
  unfold ratio
  rw [div_sub_div _ _ h0 h1,he]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_positive (n : ℕ) (hn : 0<n) : 0<gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  exact one_div_pos.mpr (mul_pos h0 h1)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem absolute_adjacent_gap (n : ℕ) (hn : 0<n) :
    |ratio n-ratio (n+1)|=gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  rw [signed_adjacent_gap n hn,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (mul_pos h0 h1)]
  rfl

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_decreases (n : ℕ) (hn : 0<n) : gap (n+1)<gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  have ht : (q n:ℚ)<q (n+2) := by
    exact_mod_cast (lt_trans (denominator_growth n) (denominator_growth (n+1)))
  have hmul := mul_lt_mul_of_pos_left ht h1
  have hd : (q n:ℚ)*(q (n+1):ℚ)<(q (n+1):ℚ)*(q (n+2):ℚ) := by
    simpa only [mul_comm (q n:ℚ) (q (n+1):ℚ)] using hmul
  exact one_div_lt_one_div_of_lt (mul_pos h0 h1) hd

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_upper_bound (n : ℕ) (hn : 0<n) :
    gap n≤1/((n:ℚ)*((n:ℚ)+1)) := by
  have h0 : (0:ℚ)<n := by exact_mod_cast hn
  have h1 : (n:ℚ)≤q n := by exact_mod_cast denominator_bound n
  have h2 : (n:ℚ)+1≤q (n+1) := by
    exact_mod_cast denominator_bound (n+1)
  apply one_div_le_one_div_of_le (mul_pos h0 (by linarith))
  exact mul_le_mul h1 h2 (by linarith) (le_trans (le_of_lt h0) h1)

-- Squared rational deviation is exactly the signed Pell invariant / q^2.
attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem ratio_squared_defect (n : ℕ) (hn : 0<n) :
    ratio n^2-2=(-1:ℚ)^n/(q n:ℚ)^2 := by
  have hq : (q n:ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive n hn))
  have he : (p n:ℚ)^2-2*(q n:ℚ)^2=(-1:ℚ)^n := by
    exact_mod_cast norm_coordinates n
  unfold ratio
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ hq)).2
  calc
    ((p n:ℚ)^2/(q n:ℚ)^2-2)*(q n:ℚ)^2 =
        (p n:ℚ)^2-2*(q n:ℚ)^2 := by
      rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hq)]
    _ = _ := he

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem even_ratio_above_squared (n : ℕ) (hn : 0<n) :
    2<ratio (2*n)^2 := by
  have h := ratio_squared_defect (2*n) (by omega)
  have hs : (-1:ℚ)^(2*n)=1 := by rw [pow_mul]; norm_num
  rw [hs] at h
  have hq : (q (2*n):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (2*n) (by omega)))
  have hp : (0:ℚ)<1/(q (2*n):ℚ)^2 := one_div_pos.mpr (sq_pos_of_ne_zero hq)
  linarith only [h,hp]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem odd_ratio_below_squared (n : ℕ) : ratio (2*n+1)^2<2 := by
  have h := ratio_squared_defect (2*n+1) (by omega)
  have hs : (-1:ℚ)^(2*n+1)= -1 := by
    rw [pow_succ (-1:ℚ) (2*n),pow_mul]
    norm_num
  rw [hs,neg_div] at h
  have hq : (q (2*n+1):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (2*n+1) (by omega)))
  have hp : (0:ℚ)<1/(q (2*n+1):ℚ)^2 := one_div_pos.mpr (sq_pos_of_ne_zero hq)
  linarith only [h,hp]

end TASA.GenezeII.Polarization

#print axioms TASA.GenezeII.Polarization.norm_even
#print axioms TASA.GenezeII.Polarization.norm_odd
#print axioms TASA.GenezeII.Polarization.norm_classes
#print axioms TASA.GenezeII.Polarization.norm_flip
#print axioms TASA.GenezeII.Polarization.norm_nonzero
#print axioms TASA.GenezeII.Polarization.norm_separation
#print axioms TASA.GenezeII.Polarization.denominator_parity
#print axioms TASA.GenezeII.Polarization.p_four_tick_ladder
#print axioms TASA.GenezeII.Polarization.q_four_tick_ladder
#print axioms TASA.GenezeII.Polarization.four_state_ladder
#print axioms TASA.GenezeII.Polarization.phase_polarity_table
#print axioms TASA.GenezeII.Polarization.separator_only_origin
#print axioms TASA.GenezeII.Polarization.positive_state
#print axioms TASA.GenezeII.Polarization.denominator_growth
#print axioms TASA.GenezeII.Polarization.denominator_bound
#print axioms TASA.GenezeII.Polarization.denominator_positive
#print axioms TASA.GenezeII.Polarization.signed_adjacent_gap
#print axioms TASA.GenezeII.Polarization.gap_positive
#print axioms TASA.GenezeII.Polarization.absolute_adjacent_gap
#print axioms TASA.GenezeII.Polarization.gap_decreases
#print axioms TASA.GenezeII.Polarization.gap_upper_bound
#print axioms TASA.GenezeII.Polarization.ratio_squared_defect
#print axioms TASA.GenezeII.Polarization.even_ratio_above_squared
#print axioms TASA.GenezeII.Polarization.odd_ratio_below_squared
