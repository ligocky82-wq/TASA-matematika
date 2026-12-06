import TASA.MetaHistory

namespace TASA

-- The calendar construction uses exactly the existing K19 orbit.
def MPH_x (n : ℕ) : ℤ := (pellPair n).1
def MPH_y (n : ℕ) : ℤ := (pellPair n).2
def MPH_P : Matrix (Fin 2) (Fin 2) ℤ := !![3,4;2,3]
def MPH_matrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![MPH_x n,2*MPH_y n;MPH_y n,MPH_x n]
def MPH_H (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := MPH_P^n-1
def MPH_N (n : ℕ) : ℕ := Int.gcd (MPH_x n-1) (MPH_y n)

theorem MPH_step (n : ℕ) :
    MPH_x (n+1)=3*MPH_x n+4*MPH_y n ∧
    MPH_y (n+1)=2*MPH_x n+3*MPH_y n := by
  simp only [MPH_x,MPH_y,pellPair,T_square]
  exact ⟨rfl,rfl⟩

theorem MPH_norm (n : ℕ) : MPH_x n^2-2*MPH_y n^2=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(MPH_step n).1,(MPH_step n).2]
    calc
      (3*MPH_x n+4*MPH_y n)^2-2*(2*MPH_x n+3*MPH_y n)^2 =
        MPH_x n^2-2*MPH_y n^2 := by ring
      _ = 1 := ih

theorem MPH_power (n : ℕ) : MPH_P^n=MPH_matrix n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_matrix,MPH_P,Matrix.mul_apply,Fin.sum_univ_succ,
        (MPH_step n).1,(MPH_step n).2] <;> ring

theorem MPH_return_entries (n : ℕ) :
    MPH_H n=!![MPH_x n-1,2*MPH_y n;MPH_y n,MPH_x n-1] := by
  rw [MPH_H,MPH_power]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MPH_matrix,Matrix.sub_apply,Matrix.one_apply]

-- Maximal common divisor of the complete return operator (not of drift alone).
theorem MPH_divisibility (n : ℕ) (m : ℕ) :
    (∀ i j : Fin 2, (m : ℤ) ∣ MPH_H n i j) ↔ m ∣ MPH_N n := by
  rw [MPH_return_entries]
  constructor
  · intro h
    have h1 : (m : ℤ) ∣ MPH_x n-1 := h 0 0
    have h2 : (m : ℤ) ∣ MPH_y n := h 1 0
    unfold MPH_N
    exact Int.dvd_gcd h1 h2
  · intro h i j
    unfold MPH_N at h
    have h1 : (m : ℤ) ∣ MPH_x n-1 := Int.dvd_trans (by exact_mod_cast h) (Int.gcd_dvd_left _ _)
    have h2 : (m : ℤ) ∣ MPH_y n := Int.dvd_trans (by exact_mod_cast h) (Int.gcd_dvd_right _ _)
    fin_cases i <;> fin_cases j
    · exact h1
    · exact dvd_mul_of_dvd_right h2 2
    · exact h2
    · exact h1

theorem MPH_drift_module (n : ℕ) :
    MPH_N n=Int.gcd (drift n+3^n-1) (MPH_y n) := by
  unfold MPH_N drift MPH_x
  congr 1
  ring

theorem MPH_history_product (n m : ℕ) :
    MPH_H (n+m)=MPH_H n+MPH_H m+MPH_H n*MPH_H m := by
  unfold MPH_H
  rw [pow_add]
  noncomm_ring

theorem MPH_positive (n : ℕ) : 0<MPH_x n ∧ 0≤MPH_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(MPH_step n).1,(MPH_step n).2]
    omega

theorem MPH_y_growth (n : ℕ) : MPH_y n<MPH_y (n+1) := by
  rw [(MPH_step n).2]
  have h := MPH_positive n
  omega

theorem MPH_pair_add (n m : ℕ) :
    MPH_x (n+m)=MPH_x n*MPH_x m+2*MPH_y n*MPH_y m ∧
    MPH_y (n+m)=MPH_y n*MPH_x m+MPH_x n*MPH_y m := by
  have h : MPH_matrix (n+m)=MPH_matrix n*MPH_matrix m := by
    rw [← MPH_power, pow_add, MPH_power, MPH_power]
  have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 0) h
  norm_num [MPH_matrix,Matrix.mul_apply,Fin.sum_univ_succ] at hx hy
  constructor <;> nlinarith

theorem MPH_even_entries (m : ℕ) :
    MPH_x (2*m)-1=4*MPH_y m^2 ∧
    MPH_y (2*m)=2*MPH_x m*MPH_y m := by
  rw [two_mul]
  rcases MPH_pair_add m m with ⟨hx,hy⟩
  rw [hx,hy]
  have h := MPH_norm m
  constructor <;> nlinarith

theorem MPH_odd_entries (m : ℕ) :
    MPH_x (2*m+1)-1=2*(MPH_x m+2*MPH_y m)^2 ∧
    MPH_y (2*m+1)=2*(MPH_x m+2*MPH_y m)*(MPH_x m+MPH_y m) := by
  rw [(MPH_step (2*m)).1,(MPH_step (2*m)).2]
  rcases MPH_even_entries m with ⟨hx,hy⟩
  have h := MPH_norm m
  constructor <;> nlinarith

-- Exact integral norm of the return state: a further bridge to W16.
theorem MPH_return_norm (n : ℕ) :
    Q (MPH_x n-1,MPH_y n)= -2*(MPH_x n-1) := by
  unfold Q
  have h := MPH_norm n
  dsimp
  nlinarith

#print axioms MPH_power
#print axioms MPH_divisibility
#print axioms MPH_drift_module
#print axioms MPH_history_product
#print axioms MPH_even_entries
#print axioms MPH_odd_entries
#print axioms MPH_return_norm
end TASA
