import Mathlib

namespace TASA

-- W14 uses its own integer generator, independent of other witnesses.
def W14_v : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let v := W14_v n; (v.1+2*v.2,v.1+v.2)

def W14_x (n : ℕ) := (W14_v n).1
def W14_y (n : ℕ) := (W14_v n).2

theorem W14_step (n : ℕ) :
    W14_x (n+1)=W14_x n+2*W14_y n ∧
    W14_y (n+1)=W14_x n+W14_y n := by
  constructor <;> rfl

theorem W14_positive (n : ℕ) : 0<W14_x n ∧ 0<W14_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).1,(W14_step n).2]
    omega

theorem W14_growth (n : ℕ) : (n : ℤ)+1 ≤ W14_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).2]
    have h := (W14_positive n).1
    push_cast
    omega

theorem W14_norm (n : ℕ) :
    W14_x n ^ 2-2*W14_y n ^ 2=(-1 : ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).1,(W14_step n).2]
    calc
      (W14_x n+2*W14_y n)^2-2*(W14_x n+W14_y n)^2 = -(W14_x n^2-2*W14_y n^2) := by ring
      _ = (-1 : ℤ)^(n+1+1) := by rw [ih,pow_succ]; ring

theorem W14_det (n : ℕ) :
    W14_x n*W14_y (n+1)-W14_y n*W14_x (n+1)=(-1 : ℤ)^(n+1) := by
  rw [(W14_step n).1,(W14_step n).2,← W14_norm n]
  ring

theorem W14_recurrence (n : ℕ) :
    W14_x (n+2)=2*W14_x (n+1)+W14_x n ∧
    W14_y (n+2)=2*W14_y (n+1)+W14_y n := by
  constructor
  · rw [(W14_step (n+1)).1,(W14_step n).1,(W14_step n).2]
    ring
  · rw [(W14_step (n+1)).2,(W14_step n).1,(W14_step n).2]
    ring

def W14_r (n : ℕ) : ℚ := (W14_x n : ℚ)/(W14_y n : ℚ)
def W14_lo (n : ℕ) := min (W14_r n) (W14_r (n+1))
def W14_hi (n : ℕ) := max (W14_r n) (W14_r (n+1))

theorem W14_width (n : ℕ) :
    |W14_r n-W14_r (n+1)|=1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)) := by
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hd : (W14_x n : ℚ)*W14_y (n+1)-(W14_y n : ℚ)*W14_x (n+1)=(-1 : ℚ)^(n+1) := by
    exact_mod_cast W14_det n
  have he : W14_r n-W14_r (n+1)=(-1 : ℚ)^(n+1)/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)) := by
    unfold W14_r
    field_simp [ne_of_gt hy,ne_of_gt hz]
    linarith
  rw [he,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (mul_pos hy hz)]

theorem W14_strict_width (n : ℕ) : W14_lo n<W14_hi n := by
  have h := W14_width n
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hn : W14_r n ≠ W14_r (n+1) := by
    intro he
    rw [he,sub_self,abs_zero] at h
    exact (ne_of_gt (one_div_pos.mpr (mul_pos hy hz))) h.symm
  unfold W14_lo W14_hi
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [min_eq_left hlt.le,max_eq_right hlt.le]
    exact hlt
  · rw [min_eq_right hgt.le,max_eq_left hgt.le]
    exact hgt

theorem W14_weighted_mediant (n : ℕ) :
    W14_r (n+2)=((W14_y n : ℚ)*W14_r n+2*(W14_y (n+1) : ℚ)*W14_r (n+1))/
      ((W14_y n : ℚ)+2*(W14_y (n+1) : ℚ)) := by
  have h1 : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have h2 : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have h3 : (0 : ℚ)<(W14_y n : ℚ)+2*(W14_y (n+1) : ℚ) := by linarith
  unfold W14_r
  rw [(W14_recurrence n).1,(W14_recurrence n).2]
  push_cast
  field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt h3]
  ring

theorem W14_mediant_between (n : ℕ) :
    W14_lo n<W14_r (n+2) ∧ W14_r (n+2)<W14_hi n := by
  have h1 : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have h2 : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have h3 : (0 : ℚ)<(W14_y n : ℚ)+2*(W14_y (n+1) : ℚ) := by linarith
  have h := W14_strict_width n
  unfold W14_lo W14_hi at *
  rw [W14_weighted_mediant]
  rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
  · rw [min_eq_left hr,max_eq_right hr] at h ⊢
    constructor
    · apply (lt_div_iff₀ h3).2
      nlinarith [mul_pos h2 (sub_pos.mpr h)]
    · apply (div_lt_iff₀ h3).2
      nlinarith [mul_pos h1 (sub_pos.mpr h)]
  · rw [min_eq_right hr,max_eq_left hr] at h ⊢
    constructor
    · apply (lt_div_iff₀ h3).2
      nlinarith [mul_pos h1 (sub_pos.mpr h)]
    · apply (div_lt_iff₀ h3).2
      nlinarith [mul_pos h2 (sub_pos.mpr h)]

theorem W14_nested (n : ℕ) :
    W14_lo n ≤ W14_lo (n+1) ∧ W14_hi (n+1) ≤ W14_hi n := by
  have h := W14_mediant_between n
  unfold W14_lo W14_hi at *
  exact ⟨le_min (min_le_right _ _) h.1.le,
    max_le (le_max_right _ _) h.2.le⟩

-- A common rational point would force the integer cross product to vanish.
theorem W14_no_common_rational (a b : ℤ) (hb : 0<b) :
    ¬ ∀ n : ℕ, W14_lo n ≤ (a : ℚ)/b ∧ (a : ℚ)/b ≤ W14_hi n := by
  intro h
  let n := b.toNat
  have hn : (n : ℤ)=b := Int.toNat_of_nonneg hb.le
  have hg := W14_growth (n+1)
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hbq : (0 : ℚ)<b := by exact_mod_cast hb
  have hbig : (b : ℚ)<W14_y (n+1) := by
    exact_mod_cast (show b<W14_y (n+1) by push_cast at hg; omega)
  have hw := W14_width n
  have hi := h n
  have hd : |(a : ℚ)/b-W14_r n|≤|W14_r n-W14_r (n+1)| := by
    unfold W14_lo W14_hi at hi
    rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
    · rw [min_eq_left hr,max_eq_right hr] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr hi.1),abs_of_nonpos (sub_nonpos.mpr hr)]
      linarith [hi.2]
    · rw [min_eq_right hr,max_eq_left hr] at hi
      rw [abs_of_nonpos (sub_nonpos.mpr hi.2),abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith [hi.1]
  rw [hw] at hd
  have he : (a : ℚ)/b-W14_r n=((a : ℚ)*W14_y n-(b : ℚ)*W14_x n)/((b : ℚ)*W14_y n) := by
    unfold W14_r
    field_simp [ne_of_gt hbq,ne_of_gt hy]
  rw [he,abs_div,abs_of_pos (mul_pos hbq hy)] at hd
  have hlt : |(a : ℚ)*W14_y n-(b : ℚ)*W14_x n|<1 := by
    have hh := (div_le_iff₀ (mul_pos hbq hy)).1 hd
    have hsmall : (1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)))*((b : ℚ)*W14_y n)<1 := by
      have heq : (1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)))*((b : ℚ)*W14_y n)=(b : ℚ)/W14_y (n+1) := by
        field_simp [ne_of_gt hy,ne_of_gt hz]
        ring
      rw [heq]
      exact (div_lt_one hz).2 hbig
    exact lt_of_le_of_lt hh hsmall
  have hint : |a*W14_y n-b*W14_x n|<1 := by exact_mod_cast hlt
  have hzero : a*W14_y n-b*W14_x n=0 := by
    have hbnd := abs_lt.mp hint
    omega
  have hsame : (a : ℚ)/b=W14_r n := by
    unfold W14_r
    apply (div_eq_div_iff (ne_of_gt hbq) (ne_of_gt hy)).2
    have hh := sub_eq_zero.mp hzero
    rw [mul_comm b (W14_x n)] at hh
    exact_mod_cast hh
  have hnext := h (n+1)
  rw [hsame] at hnext
  have hm := W14_mediant_between n
  unfold W14_lo W14_hi at *
  rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
  · rw [min_eq_left hr,max_eq_right hr] at hm
    have hn' := hnext.1
    rw [min_eq_right hm.2.le] at hn'
    linarith [hm.1]
  · rw [min_eq_right hr,max_eq_left hr] at hm
    have hn' := hnext.2
    rw [max_eq_right hm.1.le] at hn'
    linarith [hm.2]

-- Independent quadratic projection certificate on the pair algebra.
def W14_mul (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1*v.1+2*u.2*v.2,u.1*v.2+u.2*v.1)
def W14_p (u : ℚ × ℚ) := u.1
def W14_J : ℚ × ℚ := (0,1)

theorem W14_quadratic_return :
    W14_p (W14_mul W14_J W14_J)-(W14_p W14_J)^2=2 := by
  norm_num [W14_p,W14_mul,W14_J]

theorem W14_general_defect (u v : ℚ × ℚ) :
    W14_p (W14_mul u v)-W14_p u*W14_p v=2*u.2*v.2 := by
  unfold W14_mul W14_p
  ring

#print axioms W14_norm
#print axioms W14_width
#print axioms W14_nested
#print axioms W14_no_common_rational
#print axioms W14_quadratic_return
end TASA
