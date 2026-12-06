import TASA.Genesis

namespace TASA

-- I.5. Positive indices are encoded by 2*m+1 and 2*m+2.
def GC_odd (m : ℕ) : ℤ × ℤ :=
  (MPH_x m+2*MPH_y m,MPH_x m+MPH_y m)
def GC_even (m : ℕ) : ℤ × ℤ :=
  (2*MPH_y m,MPH_x m)
def GC_det (a b : ℤ × ℤ) : ℤ := a.1*b.2-a.2*b.1
def GC_bilin (a b : ℤ × ℤ) : ℤ := a.1*b.1-2*a.2*b.2

theorem GC_odd_normalization (m : ℕ) :
    (MPH_x (2*m+1)-1,MPH_y (2*m+1)) =
      ((MPH_N (2*m+1) : ℤ)*(GC_odd m).1,
       (MPH_N (2*m+1) : ℤ)*(GC_odd m).2) := by
  rw [(MPH_odd_entries m).1,(MPH_odd_entries m).2,MPH_N_odd]
  apply Prod.ext
  · simp only [GC_odd]
    ring
  · rfl

theorem GC_even_normalization (m : ℕ) :
    (MPH_x (2*m)-1,MPH_y (2*m)) =
      ((MPH_N (2*m) : ℤ)*(GC_even m).1,
       (MPH_N (2*m) : ℤ)*(GC_even m).2) := by
  rw [(MPH_even_entries m).1,(MPH_even_entries m).2,MPH_N_even]
  apply Prod.ext <;> simp only [GC_even] <;> ring

theorem GC_odd_root (m : ℕ) : GC_odd m=orbit (2*m+1) := by
  rw [orbit,G_full_tick]
  apply Prod.ext <;> simp [GC_odd,MPH_x,MPH_y,T]

theorem GC_even_root (m : ℕ) : GC_even m=J (orbit (2*m)) := by
  rw [G_full_tick]
  rfl

theorem GC_odd_norm (m : ℕ) : Q (GC_odd m)= -1 := by
  have h := MPH_norm m
  unfold GC_odd Q
  dsimp
  nlinarith

theorem GC_even_norm (m : ℕ) : Q (GC_even m)= -2 := by
  have h := MPH_norm m
  unfold GC_even Q
  dsimp
  nlinarith

theorem GC_adjacent_odd (m : ℕ) :
    GC_det (GC_odd m) (GC_even (m+1))= -1 ∧
    GC_bilin (GC_odd m) (GC_even (m+1))= -2 := by
  have h := MPH_norm m
  simp only [GC_det,GC_bilin,GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2]
  constructor <;> nlinarith

theorem GC_adjacent_even (m : ℕ) :
    GC_det (GC_even m) (GC_odd m)= -1 ∧
    GC_bilin (GC_even m) (GC_odd m)= -2 := by
  have h := MPH_norm m
  simp only [GC_det,GC_bilin,GC_odd,GC_even]
  constructor <;> nlinarith

-- I.6. A unimodular basis and its integral inverse, with typed determinant.
def GC_basis (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a.1,b.1;a.2,b.2]
def GC_inv (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-b.2,b.1;a.2,-a.1]

theorem GC_basis_det (a b : ℤ × ℤ) :
    (GC_basis a b).det=GC_det a b := by
  simp [GC_basis,GC_det,Matrix.det_fin_two,mul_comm]

theorem GC_inverse (a b : ℤ × ℤ) (h : GC_det a b= -1) :
    GC_basis a b*GC_inv a b=1 ∧ GC_inv a b*GC_basis a b=1 := by
  unfold GC_det at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [GC_basis,GC_inv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    nlinarith

theorem GC_reconstruct (a b z : ℤ × ℤ) (h : GC_det a b= -1) :
    z=(-GC_det z b*a.1-GC_det a z*b.1,
       -GC_det z b*a.2-GC_det a z*b.2) := by
  unfold GC_det at h
  apply Prod.ext
  · simp only [GC_det]
    calc
      z.1 = -(a.1*b.2-a.2*b.1)*z.1 := by rw [h]; ring
      _ = _ := by ring
  · simp only [GC_det]
    calc
      z.2 = -(a.1*b.2-a.2*b.1)*z.2 := by rw [h]; ring
      _ = _ := by ring

def GC_transition (a b c d : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  GC_basis a b*GC_inv c d

theorem GC_groupoid (a b c d e f : ℤ × ℤ) (h : GC_det c d= -1) :
    GC_transition a b c d * GC_transition c d e f =
      GC_transition a b e f := by
  unfold GC_transition
  rw [mul_assoc,← mul_assoc (GC_inv c d), (GC_inverse c d h).2,one_mul]

theorem GC_identity (a b : ℤ × ℤ) (h : GC_det a b= -1) :
    GC_transition a b a b=1 := (GC_inverse a b h).1

theorem GC_transition_inverse (a b c d : ℤ × ℤ)
    (ha : GC_det a b= -1) (hc : GC_det c d= -1) :
    GC_transition a b c d * GC_transition c d a b=1 ∧
    GC_transition c d a b * GC_transition a b c d=1 := by
  constructor
  · rw [GC_groupoid a b c d a b hc,GC_identity a b ha]
  · rw [GC_groupoid c d a b c d ha,GC_identity c d hc]

theorem GC_transition_det (a b c d : ℤ × ℤ)
    (ha : GC_det a b= -1) (hc : GC_det c d= -1) :
    (GC_transition a b c d).det=1 := by
  have hi : (GC_inv c d).det= -1 := by
    have h := congrArg Matrix.det (GC_inverse c d hc).1
    rw [Matrix.det_mul,GC_basis_det,hc,Matrix.det_one] at h
    linarith
  rw [GC_transition,Matrix.det_mul,GC_basis_det,ha,hi]
  norm_num

#print axioms GC_odd_normalization
#print axioms GC_even_normalization
#print axioms GC_adjacent_odd
#print axioms GC_adjacent_even
#print axioms GC_reconstruct
#print axioms GC_groupoid
#print axioms GC_transition_det
end TASA
