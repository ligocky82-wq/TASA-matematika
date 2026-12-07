import TASA.ClosureAudit

namespace TASAAppendixX
open TASA

-- X.1: coordinate form for every integral 2 by 2 matrix.
def act (a b c d : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a*v.1+b*v.2,c*v.1+d*v.2)

def area (v w : ℤ × ℤ) : ℤ := v.1*w.2-v.2*w.1

def form (a b c d : ℤ) (v : ℤ × ℤ) : ℤ :=
  area v (act a b c d v)

theorem X1_area_transport (a b c d : ℤ) (v : ℤ × ℤ) :
    form a b c d (act a b c d v) = (a*d-b*c)*form a b c d v := by
  unfold form area act
  dsimp
  ring

theorem X1_orientation (a b c d : ℤ) (hdet : a*d-b*c = -1)
    (v : ℤ × ℤ) :
    form a b c d (act a b c d v) = -form a b c d v := by
  rw [X1_area_transport, hdet, neg_one_mul]

theorem X1_trace_zero_has_null (a b c d : ℤ)
    (hdet : a*d-b*c = -1) (htr : a+d = 0) :
    ∃ v : ℤ × ℤ, v ≠ (0,0) ∧ form a b c d v = 0 := by
  by_cases ha : a+1 = 0
  · have hd : d+1 ≠ 0 := by omega
    refine ⟨(b,d+1), ?_, ?_⟩
    · intro he
      exact hd (congrArg Prod.snd he)
    · unfold form area act
      dsimp
      linear_combination -b*hdet - b*htr
  · refine ⟨(a+1,c), ?_, ?_⟩
    · intro he
      exact ha (congrArg Prod.fst he)
    · unfold form area act
      dsimp
      linear_combination c*hdet + c*htr

-- X.3: reflect divisibility using the exact order already proved in TASA.
theorem X3_dvd_iff (a b : ℕ) (ha : 0 < a) :
    MPH_N a ∣ MPH_N b ↔ a ∣ b := by
  constructor
  · intro h
    have hr := orderOf_dvd_of_pow_eq_one ((MPH_mod_return_iff _ _).mpr h)
    rwa [MPH_exact_order a ha] at hr
  · exact GC_N_dvd a b

theorem X3_eq_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    MPH_N a = MPH_N b ↔ a = b := by
  constructor
  · intro h
    apply Nat.dvd_antisymm
    · apply (X3_dvd_iff a b ha).mp
      rw [h]
    · apply (X3_dvd_iff b a hb).mp
      rw [h]
  · rintro rfl
    rfl

theorem N_one : MPH_N 1 = 2 := by decide

theorem X3_gcd_iff (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    Nat.gcd (MPH_N a) (MPH_N b) = 2 ↔ Nat.gcd a b = 1 := by
  rw [GC_N_gcd, ← N_one]
  have hg : 0 < Nat.gcd a b := by
    apply Nat.pos_of_ne_zero
    intro hz
    have h := Nat.gcd_dvd_left a b
    rw [hz] at h
    exact (Nat.ne_of_gt ha) (Nat.zero_dvd.mp h)
  exact X3_eq_iff _ _ hg (by decide)

-- X.2: lift the period of the orientation-reversing half-tick.
def halfTick (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![1,2;1,1]

theorem halfTick_sq (m : ℕ) : halfTick m ^ 2 = MPH_modP m := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfTick, MPH_modP, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N_even (n : ℕ) : 2 ∣ MPH_N n := by
  rw [← N_one]
  exact GC_N_dvd 1 n (one_dvd n)

theorem halfTick_order_two : orderOf (halfTick 2) = 2 := by
  have hs : halfTick 2 ^ 2 = 1 := by decide
  have hd := orderOf_dvd_of_pow_eq_one hs
  have hp : 0 < orderOf (halfTick 2) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hd
    exact (by decide : (2 : ℕ) ≠ 0) (Nat.zero_dvd.mp hd)
  have hle : orderOf (halfTick 2) ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hne : halfTick 2 ≠ 1 := by decide
  have hne1 : orderOf (halfTick 2) ≠ 1 := by
    intro h
    have hh := pow_orderOf_eq_one (halfTick 2)
    rw [h, pow_one] at hh
    exact hne hh
  omega

theorem halfTick_reduce (m : ℕ) (hm : 2 ∣ m) :
    ((ZMod.castHom hm (ZMod 2)).mapMatrix :
      Matrix (Fin 2) (Fin 2) (ZMod m) →+* Matrix (Fin 2) (Fin 2) (ZMod 2))
      (halfTick m) = halfTick 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTick, RingHom.mapMatrix_apply]

theorem X2_return_iff (n k : ℕ) (hn : 0 < n) :
    halfTick (MPH_N n) ^ k = 1 ↔ 2*n ∣ k := by
  constructor
  · intro h
    let f : Matrix (Fin 2) (Fin 2) (ZMod (MPH_N n)) →+*
        Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      (ZMod.castHom (N_even n) (ZMod 2)).mapMatrix
    have hred := congrArg f h
    rw [map_pow, map_one] at hred
    change ((ZMod.castHom (N_even n) (ZMod 2)).mapMatrix
      (halfTick (MPH_N n))) ^ k = 1 at hred
    rw [halfTick_reduce] at hred
    have hd := orderOf_dvd_of_pow_eq_one hred
    rw [halfTick_order_two] at hd
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul, halfTick_sq] at h
    have hj := orderOf_dvd_of_pow_eq_one h
    rw [MPH_exact_order n hn] at hj
    obtain ⟨l,rfl⟩ := hj
    exact ⟨l, by ring⟩
  · intro h
    obtain ⟨j,rfl⟩ := h
    rw [pow_mul, pow_mul, halfTick_sq]
    have hret := (MPH_mod_return_iff (MPH_N n) n).mpr (dvd_refl _)
    rw [hret, one_pow]

theorem X2_order (n : ℕ) (hn : 0 < n) :
    orderOf (halfTick (MPH_N n)) = 2*n ∧
    orderOf (MPH_modP (MPH_N n)) = n := by
  refine ⟨?_, MPH_exact_order n hn⟩
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((X2_return_iff n (2*n) hn).mpr (dvd_refl _))
  · exact (X2_return_iff n _ hn).mp (pow_orderOf_eq_one _)

end TASAAppendixX
