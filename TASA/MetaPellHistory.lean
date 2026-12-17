import TASA.MetaHistory

namespace TASA

-- The calendar construction uses exactly the existing K19 orbit.
def MPH_x (n : ℕ) : ℤ := (pellPair n).1
def MPH_y (n : ℕ) : ℤ := (pellPair n).2
def MPH_P : Matrix (Fin 2) (Fin 2) ℤ := !![3,4;2,3]
def MPH_matrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![MPH_x n,2*MPH_y n;MPH_y n,MPH_x n]
attribute [-instance] Int.instNormedCommRing in
def MPH_H (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := MPH_P^n-1
def MPH_N (n : ℕ) : ℕ := Int.gcd (MPH_x n-1) (MPH_y n)

theorem MPH_step (n : ℕ) :
    MPH_x (n+1)=3*MPH_x n+4*MPH_y n ∧
    MPH_y (n+1)=2*MPH_x n+3*MPH_y n := by
  change (T (T (pellPair n))).1 = _ ∧ (T (T (pellPair n))).2 = _
  rcases h : pellPair n with ⟨x,y⟩
  simp only [T,MPH_x,MPH_y,h]
  constructor <;> ring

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

attribute [-instance] Int.instNormedCommRing in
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
    exact_mod_cast (Int.dvd_coe_gcd h1 h2)
  · intro h i j
    unfold MPH_N at h
    have hg : (m : ℤ) ∣ ((Int.gcd (MPH_x n-1) (MPH_y n) : ℕ) : ℤ) := by exact_mod_cast h
    have h1 : (m : ℤ) ∣ MPH_x n-1 := dvd_trans hg Int.gcd_dvd_left
    have h2 : (m : ℤ) ∣ MPH_y n := dvd_trans hg Int.gcd_dvd_right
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

attribute [-instance] Int.instNormedCommRing in
theorem MPH_pair_add (n m : ℕ) :
    MPH_x (n+m)=MPH_x n*MPH_x m+2*MPH_y n*MPH_y m ∧
    MPH_y (n+m)=MPH_y n*MPH_x m+MPH_x n*MPH_y m := by
  have h : MPH_matrix (n+m)=MPH_matrix n*MPH_matrix m := by
    rw [← MPH_power, pow_add, MPH_power, MPH_power]
  have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 0) h
  norm_num [MPH_matrix,Matrix.mul_apply,Fin.sum_univ_succ] at hx hy
  constructor <;> nlinarith

attribute [-instance] Int.instNormedCommRing in
theorem MPH_even_entries (m : ℕ) :
    MPH_x (2*m)-1=4*MPH_y m^2 ∧
    MPH_y (2*m)=2*MPH_x m*MPH_y m := by
  rw [two_mul]
  rcases MPH_pair_add m m with ⟨hx,hy⟩
  rw [hx,hy]
  have h := MPH_norm m
  constructor <;> nlinarith

attribute [-instance] Int.instNormedCommRing in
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

-- Bezout certificates are obtained directly from the unit norm.
attribute [-instance] Int.instNormedCommRing in
theorem MPH_coprime_even (m : ℕ) : Int.gcd (2*MPH_y m) (MPH_x m)=1 := by
  have h := MPH_norm m
  have hg : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ (1 : ℤ) := by
    have ha : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ 2*MPH_y m := Int.gcd_dvd_left
    have hb : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ MPH_x m := Int.gcd_dvd_right
    have he : MPH_x m*MPH_x m-(2*MPH_y m)*MPH_y m=1 := by nlinarith
    rw [← he]
    exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  have hn : Int.gcd (2*MPH_y m) (MPH_x m) ∣ 1 := by exact_mod_cast hg
  exact Nat.dvd_one.mp hn

attribute [-instance] Int.instNormedCommRing in
theorem MPH_coprime_odd (m : ℕ) :
    Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m)=1 := by
  have h := MPH_norm m
  have ha : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣
      MPH_x m+2*MPH_y m := Int.gcd_dvd_left
  have hb : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣
      MPH_x m+MPH_y m := Int.gcd_dvd_right
  have he : 2*(MPH_x m+MPH_y m)*(MPH_x m+MPH_y m)-
      (MPH_x m+2*MPH_y m)*(MPH_x m+2*MPH_y m)=1 := by nlinarith
  have hg : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣ (1 : ℤ) := by
    rw [← he]
    exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  have hn : Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) ∣ 1 := by exact_mod_cast hg
  exact Nat.dvd_one.mp hn

theorem MPH_N_even (m : ℕ) : (MPH_N (2*m) : ℤ)=2*MPH_y m := by
  unfold MPH_N
  rw [(MPH_even_entries m).1,(MPH_even_entries m).2]
  have h1 : 4*MPH_y m^2=(2*MPH_y m)*(2*MPH_y m) := by ring
  have h2 : 2*MPH_x m*MPH_y m=(2*MPH_y m)*MPH_x m := by ring
  rw [h1,h2,Int.gcd_mul_left,MPH_coprime_even,Nat.mul_one]
  rw [Int.natAbs_of_nonneg (by have h := (MPH_positive m).2; omega)]

theorem MPH_N_odd (m : ℕ) : (MPH_N (2*m+1) : ℤ)=2*(MPH_x m+2*MPH_y m) := by
  unfold MPH_N
  rw [(MPH_odd_entries m).1,(MPH_odd_entries m).2]
  have h1 : 2*(MPH_x m+2*MPH_y m)^2 =
      (2*(MPH_x m+2*MPH_y m))*(MPH_x m+2*MPH_y m) := by ring
  rw [h1,Int.gcd_mul_left,MPH_coprime_odd,Nat.mul_one]
  rw [Int.natAbs_of_nonneg (by have h := MPH_positive m; omega)]

theorem MPH_norm_even (m : ℕ) :
    Q (MPH_x (2*m)-1,MPH_y (2*m))= -2*(MPH_N (2*m) : ℤ)^2 := by
  rw [MPH_return_norm,(MPH_even_entries m).1,MPH_N_even]
  ring

theorem MPH_norm_odd (m : ℕ) :
    Q (MPH_x (2*m+1)-1,MPH_y (2*m+1))= -(MPH_N (2*m+1) : ℤ)^2 := by
  rw [MPH_return_norm,(MPH_odd_entries m).1,MPH_N_odd]
  ring

theorem MPH_y_mono : StrictMono MPH_y := strictMono_nat_of_lt_succ MPH_y_growth

theorem MPH_no_short_divisor (n r : ℕ) (hr : 0<r) (hn : r<n) (hd : r ∣ n) :
    ¬ MPH_N n ∣ MPH_N r := by
  intro h
  have hdiv := (MPH_divisibility r (MPH_N n)).mpr h
  have hy : (MPH_N n : ℤ) ∣ MPH_y r := by
    have he := hdiv 1 0
    rw [MPH_return_entries] at he
    exact he
  have hypos : 0<MPH_y r := by
    have he := MPH_y_mono hr
    change 0<MPH_y r at he
    exact he
  obtain ⟨k,hk⟩ := hd
  have hk2 : 2≤k := by
    by_contra hh
    have hcases : k=0 ∨ k=1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at hk; omega
    · simp [h1] at hk; omega
  have hhalf : r≤n/2 := by
    have hh : r*2≤r*k := Nat.mul_le_mul_left r hk2
    omega
  have hbound : MPH_y r≤MPH_y (n/2) := MPH_y_mono.monotone hhalf
  have hlt : MPH_y r<(MPH_N n : ℤ) := by
    have hncase : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
    rcases hncase with he | ho
    · conv_rhs => rw [he,MPH_N_even]
      omega
    · conv_rhs => rw [ho,MPH_N_odd]
      have hp := MPH_positive (n/2)
      omega
  have hle := Int.le_of_dvd hypos hy
  omega

#print axioms MPH_N_even
#print axioms MPH_N_odd
#print axioms MPH_norm_even
#print axioms MPH_norm_odd
#print axioms MPH_no_short_divisor

def MPH_modP (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![3,4;2,3]

theorem MPH_mod_power (m n : ℕ) :
    MPH_modP m ^ n =
      !![(MPH_x n : ZMod m),2*(MPH_y n : ZMod m);
         (MPH_y n : ZMod m),(MPH_x n : ZMod m)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_x,MPH_y,pellPair,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih,(MPH_step n).1,(MPH_step n).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_modP,Matrix.mul_apply,Fin.sum_univ_succ,Int.cast_add,Int.cast_mul] <;> ring

theorem MPH_mod_return_iff (m n : ℕ) :
    MPH_modP m ^ n=1 ↔ m ∣ MPH_N n := by
  rw [MPH_mod_power]
  constructor
  · intro h
    have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 0 0) h
    have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 1 0) h
    simp [Matrix.one_apply] at hx hy
    have h1 : (m : ℤ) ∣ MPH_x n-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hx,sub_self]
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_y n) m).mp hy
    unfold MPH_N
    exact_mod_cast (Int.dvd_coe_gcd h1 h2)
  · intro h
    have hd := (MPH_divisibility n m).mpr h
    have hx := hd 0 0
    have hy := hd 1 0
    rw [MPH_return_entries] at hx hy
    change (m : ℤ) ∣ MPH_x n-1 at hx
    change (m : ℤ) ∣ MPH_y n at hy
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_x n-1) m).mpr hx
    push_cast at h1
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_y n) m).mpr hy
    have hx1 : (MPH_x n : ZMod m)=1 := sub_eq_zero.mp h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,hx1,h2]

theorem MPH_exact_order (n : ℕ) (hn : 0<n) :
    orderOf (MPH_modP (MPH_N n))=n := by
  have hp := (MPH_mod_return_iff (MPH_N n) n).mpr (dvd_refl _)
  have hd := orderOf_dvd_of_pow_eq_one hp
  have hr : 0<orderOf (MPH_modP (MPH_N n)) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hd
    exact (Nat.ne_of_gt hn) (Nat.zero_dvd.mp hd)
  have hle := Nat.le_of_dvd hn hd
  by_contra he
  have hlt : orderOf (MPH_modP (MPH_N n))<n := lt_of_le_of_ne hle he
  exact MPH_no_short_divisor n _ hr hlt hd
    ((MPH_mod_return_iff _ _).mp (pow_orderOf_eq_one _))

#print axioms MPH_mod_return_iff
#print axioms MPH_exact_order

end TASA
