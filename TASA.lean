import Mathlib

namespace TASA

def compressed {D C : Type*} (i : D → C) (p : C → D)
    (L : C → C) : D → D := p ∘ L ∘ i

theorem compression_defect {D C : Type*} [AddCommGroup D]
    (i : D → C) (p : C → D) (A B : C → C) (x : D) :
    compressed i p (A ∘ B) x -
      compressed i p A (compressed i p B x) =
    p (A (B (i x))) - p (A (i (p (B (i x))))) := by
  rfl

theorem composition_exact {D C : Type*}
    (i : D → C) (p : C → D) (A B : C → C)
    (h : ∀ x, i (p (B (i x))) = B (i x)) :
    compressed i p (A ∘ B) =
      compressed i p A ∘ compressed i p B := by
  funext x
  change p (A (B (i x))) = p (A (i (p (B (i x)))))
  rw [h x]

theorem K19 (a b c d : ℤ) :
    (a*a + b*c) - a*a = b*c ∧
      b*c = -(a*a - (a+d)*a + (a*d-b*c)) := by
  constructor <;> ring

def T (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 2*v.2, v.1 + v.2)
def Tinverse (v : ℤ × ℤ) : ℤ × ℤ := (-v.1 + 2*v.2, v.1 - v.2)
def Q (v : ℤ × ℤ) : ℤ := v.1^2 - 2*v.2^2

theorem pell_invariant (v : ℤ × ℤ) : Q (T v) = -Q v := by
  unfold Q T
  dsimp
  ring

theorem T_inverse (v : ℤ × ℤ) : Tinverse (T v) = v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> simp [Tinverse, T] <;> ring

theorem T_square (x y : ℤ) :
    T (T (x,y)) = (3*x+4*y,2*x+3*y) := by
  apply Prod.ext <;> simp [T] <;> ring

def orbit : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => T (orbit n)

theorem orbit_invariant (n : ℕ) : Q (orbit n) = (-1 : ℤ)^n := by
  induction n with
  | zero => norm_num [orbit, Q]
  | succ n ih =>
    rw [orbit, pell_invariant, ih, pow_succ]
    ring

#print axioms compression_defect
#print axioms composition_exact
#print axioms K19
#print axioms pell_invariant
#print axioms orbit_invariant


section LinearDefect
variable {R D C : Type*} [Ring R]
  [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]

theorem linear_defect (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (A B : C →ₗ[R] C) (x : D) :
    p (A (B (i x))) - p (A (i (p (B (i x))))) =
      p (A (B (i x) - i (p (B (i x))))) := by
  simp only [map_sub]

theorem projection_idempotent (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (h : ∀ x, p (i x) = x) (y : C) :
    i (p (i (p y))) = i (p y) := by
  rw [h (p y)]

theorem residual_in_kernel (i : D →ₗ[R] C) (p : C →ₗ[R] D)
    (h : ∀ x, p (i x) = x) (y : C) :
    p (y - i (p y)) = 0 := by
  rw [map_sub, h, sub_self]

end LinearDefect

#print axioms linear_defect
#print axioms projection_idempotent
#print axioms residual_in_kernel


section K20

def Pmod (m : ℕ) (v : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (3*v.1+4*v.2, 2*v.1+3*v.2)

def areaMod (m : ℕ) (v : ZMod m × ZMod m) : ZMod m :=
  2*v.1*v.2

def pOrbit (m : ℕ) : ℕ → ZMod m × ZMod m
  | 0 => (1,0)
  | n+1 => Pmod m (pOrbit m n)

theorem K20_half_period (v : ZMod 5 × ZMod 5) :
    (Pmod 5)^[3] v = (-v.1,-v.2) := by
  revert v
  decide

theorem K20_full_period (v : ZMod 5 × ZMod 5) :
    (Pmod 5)^[6] v = v := by
  revert v
  decide

theorem K20_exact_period :
    (∀ n : Fin 5, pOrbit 5 (n.val+1) ≠ pOrbit 5 0) ∧
      pOrbit 5 6 = pOrbit 5 0 := by
  decide

theorem K20_area_sign (v : ZMod 5 × ZMod 5) :
    areaMod 5 (-v.1,-v.2) = areaMod 5 v := by
  unfold areaMod
  dsimp
  ring

theorem K20_area_word :
    (List.range 6).map (fun n => areaMod 5 (pOrbit 5 n)) =
      [0,2,3,0,2,3] := by
  decide

theorem K20_area_period (n : ℕ) :
    areaMod 5 (pOrbit 5 (n+3)) = areaMod 5 (pOrbit 5 n) := by
  change areaMod 5 ((Pmod 5)^[3] (pOrbit 5 n)) = _
  rw [K20_half_period, K20_area_sign]

end K20

#print axioms K20_half_period
#print axioms K20_full_period
#print axioms K20_exact_period
#print axioms K20_area_sign
#print axioms K20_area_word
#print axioms K20_area_period


section K20Completion

theorem K20_zero_one (n : ℕ) : areaMod 1 (pOrbit 1 n) = 0 := by
  exact Subsingleton.elim _ _

theorem K20_zero_two (n : ℕ) : areaMod 2 (pOrbit 2 n) = 0 := by
  have h : ∀ v : ZMod 2 × ZMod 2, areaMod 2 v = 0 := by decide
  exact h _

theorem K20_zero_three (n : ℕ) : areaMod 3 (pOrbit 3 n) = 0 := by
  have h : ∀ v : ZMod 3 × ZMod 3,
      areaMod 3 v = 0 → areaMod 3 (Pmod 3 v) = 0 := by decide
  induction n with
  | zero => decide
  | succ n ih => exact h _ ih

theorem K20_zero_four (n : ℕ) : areaMod 4 (pOrbit 4 n) = 0 := by
  have h : ∀ v : ZMod 4 × ZMod 4,
      areaMod 4 v = 0 → areaMod 4 (Pmod 4 v) = 0 := by decide
  induction n with
  | zero => decide
  | succ n ih => exact h _ ih

theorem K20_minimality (m : ℕ) (hm : 0 < m) (hm5 : m < 5) (n : ℕ) :
    areaMod m (pOrbit m n) = 0 := by
  interval_cases m
  · exact K20_zero_one n
  · exact K20_zero_two n
  · exact K20_zero_three n
  · exact K20_zero_four n

theorem K20_three_distinct :
    areaMod 5 (pOrbit 5 0) ≠ areaMod 5 (pOrbit 5 1) ∧
    areaMod 5 (pOrbit 5 0) ≠ areaMod 5 (pOrbit 5 2) ∧
    areaMod 5 (pOrbit 5 1) ≠ areaMod 5 (pOrbit 5 2) := by
  decide

def K20_reduce (k : ZMod 6) : ZMod 3 := (k.val : ZMod 3)

def K20_phaseHom : ZMod 6 →+ ZMod 3 where
  toFun := K20_reduce
  map_zero' := by decide
  map_add' := by decide

theorem K20_kernel (k : ZMod 6) :
    K20_reduce k = 0 ↔ k = 0 ∨ k = 3 := by
  revert k
  decide

theorem K20_surjective : Function.Surjective K20_phaseHom := by
  intro k
  have h : ∀ a : ZMod 3, K20_reduce (a.val : ZMod 6) = a := by decide
  exact ⟨(k.val : ZMod 6), h k⟩

noncomputable def K20_quotientIso :
    (ZMod 6 ⧸ K20_phaseHom.ker) ≃+ ZMod 3 :=
  QuotientAddGroup.quotientKerEquivOfSurjective K20_phaseHom K20_surjective

theorem K20_cosetCriterion (a b : ZMod 6) :
    K20_reduce a = K20_reduce b ↔ a = b ∨ a = b + 3 := by
  revert a b
  decide

def K20_matrixPower (k : ZMod 6) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  (!![3,4;2,3] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ^ k.val

theorem K20_matrixFaithful (a b : ZMod 6) :
    K20_matrixPower a = K20_matrixPower b ↔ a = b := by
  revert a b
  decide

theorem K20_matrixComposition (a b : ZMod 6) :
    K20_matrixPower (a+b) = K20_matrixPower a * K20_matrixPower b := by
  revert a b
  decide

theorem K20_matrixSign :
    K20_matrixPower 0 = 1 ∧ K20_matrixPower 3 = -1 := by decide

theorem K20_areaFactors (k : ZMod 6) :
    areaMod 5 (pOrbit 5 k.val) =
      (if K20_reduce k = 0 then 0 else if K20_reduce k = 1 then 2 else 3) := by
  revert k
  decide

end K20Completion

#print axioms K20_minimality
#print axioms K20_three_distinct
#print axioms K20_kernel
#print axioms K20_quotientIso
#print axioms K20_matrixFaithful
#print axioms K20_matrixComposition
#print axioms K20_matrixSign
#print axioms K20_areaFactors


section K21

def L (v u : ℤ × ℤ) : ℤ := 2*v.1*u.1-4*v.2*u.2
def J (v : ℤ × ℤ) : ℤ × ℤ := (2*v.2,v.1)
def U (v : ℤ × ℤ) : ℤ × ℤ :=
  (2*v.1+4*v.2,2*v.1+2*v.2)

theorem K21_increment (x y a b : ℤ) :
    Q (x+a,y+b) - Q (x,y) = L (x,y) (a,b) + Q (a,b) := by
  simp only [Q,L]
  ring

theorem K21_J_square (x y : ℤ) : J (J (x,y)) = (2*x,2*y) := by
  rfl

theorem K21_lost_linear (x y : ℤ) : L (x,y) (J (x,y)) = 0 := by
  simp only [L,J]
  ring

theorem K21_lost_quadratic (x y : ℤ) :
    Q (J (x,y)) = -2 * Q (x,y) := by
  simp only [Q,J]
  ring

theorem K21_T_change (v : ℤ × ℤ) : Q (T v) - Q v = -2*Q v := by
  rw [pell_invariant]
  ring

theorem K21_comp_linear (x y : ℤ) :
    L (x,y) (U (x,y)) = 4*Q (x,y) := by
  simp only [L,U,Q]
  ring

theorem K21_comp_quadratic (x y : ℤ) :
    Q (U (x,y)) = -4*Q (x,y) := by
  simp only [U,Q]
  ring

theorem K21_P_change (v : ℤ × ℤ) : Q (T (T v)) - Q v = 0 := by
  rw [pell_invariant, pell_invariant]
  ring

theorem K21_orbit_lost (n : ℕ) :
    Q (orbit (n+1)) - Q (orbit n) = -2 * (-1 : ℤ)^n := by
  change Q (T (orbit n)) - Q (orbit n) = _
  rw [K21_T_change, orbit_invariant]

theorem K21_midpoint_integer (x y a b : ℤ) :
    2*(Q (a,b)-Q (x,y)) = L (x+a,y+b) (a-x,b-y) := by
  simp only [Q,L]
  ring

theorem K21_midpoint_rational (x y a b : ℚ) :
    (a^2-2*b^2)-(x^2-2*y^2) =
      2*((x+a)/2)*(a-x)-4*((y+b)/2)*(b-y) := by
  ring

end K21

#print axioms K21_increment
#print axioms K21_lost_linear
#print axioms K21_lost_quadratic
#print axioms K21_comp_linear
#print axioms K21_comp_quadratic
#print axioms K21_orbit_lost
#print axioms K21_midpoint_integer
#print axioms K21_midpoint_rational


section K22

def falling (n : ℕ) (x : ℚ) : ℚ :=
  match n with
  | 0 => 1
  | k+1 => falling k x * (x-k)

theorem K22_shift_factor (n : ℕ) (x : ℚ) :
    falling (n+1) (x+1) = (x+1)*falling n x := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    change falling (n+1) (x+1) * (x+1-(↑(n+1) : ℚ)) =
      (x+1)*(falling n x * (x-n))
    rw [ih, Nat.cast_succ]
    ring

theorem K22_difference (n : ℕ) (x : ℚ) :
    falling (n+1) (x+1) - falling (n+1) x =
      (n+1 : ℚ)*falling n x := by
  rw [K22_shift_factor]
  simp only [falling]
  ring

theorem K22_product_defect (x : ℚ) :
    falling 2 x - falling 1 x * falling 1 x = -x := by
  norm_num [falling]
  ring

open Polynomial in
theorem K22_no_algebra_intertwiner
    (V : ℚ[X] →ₐ[ℚ] ℚ[X])
    (h : ∀ f : ℚ[X], (V f).comp (X+1) - V f =
      V (derivative f)) : False := by
  have h1 := h X
  rw [derivative_X, map_one] at h1
  have h2 := h (X*X)
  simp only [derivative_mul, derivative_X, one_mul, mul_one,
    map_add, map_mul] at h2
  rw [mul_comp] at h2
  have hs : (V X).comp (X+1) = V X + 1 := by
    linear_combination h1
  rw [hs] at h2
  have hz : (1 : ℚ[X]) = 0 := by
    linear_combination h2
  exact one_ne_zero hz

end K22

#print axioms K22_difference
#print axioms K22_product_defect
#print axioms K22_no_algebra_intertwiner


section K23

variable {F : Type*} [Field F] [CharZero F]

theorem K23_midpoint_forced (x h m : F) (hn : h ≠ 0)
    (hq : (x+h)^2-x^2 = h*(2*m)) :
    m = x+h/2 := by
  have hh : h*(2*m-2*x-h) = 0 := by
    linear_combination -hq
  have hz := (mul_eq_zero.mp hh).resolve_left hn
  linear_combination hz / 2

theorem K23_cubic_residual (x h : F) :
    (x+h)^3-x^3-h*(3*(x+h/2)^2) = h^3/4 := by
  ring

theorem K23_no_common_point (x h : F) (hn : h ≠ 0) :
    ¬ ∃ m : F, (x+h)^2-x^2 = h*(2*m) ∧
      (x+h)^3-x^3 = h*(3*m^2) := by
  rintro ⟨m,hq,hc⟩
  rw [K23_midpoint_forced x h m hn hq] at hc
  have hr := K23_cubic_residual x h
  rw [hc, sub_self] at hr
  exact (div_ne_zero (pow_ne_zero 3 hn) (by norm_num : (4 : F) ≠ 0)) hr.symm

theorem K23_integer_witness :
    ((0:ℤ)+2)^2-0^2 = 2*(2*1) ∧
    ((0:ℤ)+2)^3-0^3 ≠ 2*(3*1^2) := by
  norm_num

end K23

#print axioms K23_midpoint_forced
#print axioms K23_cubic_residual
#print axioms K23_no_common_point
#print axioms K23_integer_witness


section K24

theorem K24_orbit_odd (n : ℕ) : (orbit n).1 % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((orbit n).1 + 2*(orbit n).2) % 2 = 1
    omega

theorem K24_no_integer_midpoint (n : ℕ) :
    ¬ ∃ z : ℤ, 2*z = (orbit n).2 + (T (orbit n)).2 := by
  rintro ⟨z,hz⟩
  have ho := K24_orbit_odd n
  change 2*z = (orbit n).2 + ((orbit n).1 + (orbit n).2) at hz
  omega

theorem K24_midpoint_norm (x y : ℚ) :
    (x+y)^2-2*(x/2+y)^2 = (x^2-2*y^2)/2 := by ring

theorem K24_sum_norm (x y : ℤ) :
    Q (2*x+2*y,x+2*y) = 2*Q (x,y) := by
  simp only [Q]
  ring

theorem K24_weighted_norm (x y : ℤ) :
    Q (3*x+4*y,2*x+3*y) = Q (x,y) := by
  simp only [Q]
  ring

theorem K24_midpoint_defect (x y a b : ℚ)
    (hy : 0 < y) (hb : 0 < b) :
    (x/y+a/b)/2-(x+a)/(y+b) =
      (b-y)*(x*b-y*a)/(2*y*b*(y+b)) := by
  have hyb : y+b ≠ 0 := ne_of_gt (add_pos hy hb)
  field_simp [ne_of_gt hy, ne_of_gt hb, hyb]
  ring

theorem K24_pell_defect (x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    (x/y+(x+2*y)/(x+y))/2-(2*x+2*y)/(x+2*y) =
      x*(x^2-2*y^2)/(2*y*(x+y)*(x+2*y)) := by
  have hxy : x+y ≠ 0 := ne_of_gt (add_pos hx hy)
  have hxy2 : x+2*y ≠ 0 := ne_of_gt (by positivity)
  field_simp [ne_of_gt hy,hxy,hxy2]
  ring

theorem K24_ratio_collision :
    (3:ℚ)/2 = 6/4 ∧ (1+3:ℚ)/(1+2) ≠ (1+6:ℚ)/(1+4) := by
  norm_num

end K24

#print axioms K24_orbit_odd
#print axioms K24_no_integer_midpoint
#print axioms K24_midpoint_norm
#print axioms K24_midpoint_defect
#print axioms K24_pell_defect
#print axioms K24_ratio_collision


section K24Completion

theorem K24_orbit_positive (n : ℕ) :
    0 < (orbit n).1 ∧ 0 ≤ (orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (orbit n).1 + 2*(orbit n).2 ∧
      0 ≤ (orbit n).1 + (orbit n).2
    omega

theorem K24_orbit_y_positive (n : ℕ) :
    0 < (orbit (n+1)).2 := by
  have hp := K24_orbit_positive n
  change 0 < (orbit n).1 + (orbit n).2
  omega

theorem K24_determinant (x y : ℤ) :
    x*(x+y)-y*(x+2*y) = Q (x,y) := by
  simp only [Q]
  ring

theorem K24_oriented_numerator (n : ℕ) :
    (orbit n).1 *
      ((orbit n).1*(T (orbit n)).2 -
        (orbit n).2*(T (orbit n)).1) =
    (orbit n).1 * (-1 : ℤ)^n := by
  change (orbit n).1 *
    ((orbit n).1*((orbit n).1+(orbit n).2) -
      (orbit n).2*((orbit n).1+2*(orbit n).2)) = _
  rw [K24_determinant, orbit_invariant]

theorem K24_no_ratio_sum
    (F : ℚ → ℚ → ℚ)
    (h : ∀ x y a b : ℚ, 0 < y → 0 < b →
      F (x/y) (a/b) = (x+a)/(y+b)) : False := by
  have h1 := h 1 1 3 2 (by norm_num) (by norm_num)
  have h2 := h 1 1 6 4 (by norm_num) (by norm_num)
  have he : (3:ℚ)/2 = 6/4 := by norm_num
  rw [← he] at h2
  have hc := h1.symm.trans h2
  norm_num at hc

end K24Completion

#print axioms K24_orbit_positive
#print axioms K24_oriented_numerator
#print axioms K24_no_ratio_sum


section DiscreteCalculus

theorem T_inverse_right (v : ℤ × ℤ) : T (Tinverse v) = v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> simp [T,Tinverse] <;> ring

def pellEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := T
  invFun := Tinverse
  left_inv := T_inverse
  right_inv := T_inverse_right

variable {A R : Type*}

def shift (s : A → A) (f : A → R) : A → R := fun v => f (s v)
def delta [Sub R] (s : A → A) (f : A → R) : A → R :=
  fun v => f (s v) - f v

theorem shift_mul [Mul R] (s : A → A) (f g : A → R) (v : A) :
    shift s (fun a => f a * g a) v = shift s f v * shift s g v := rfl

theorem delta_product [Ring R] (s : A → A) (f g : A → R) (v : A) :
    delta s (fun a => f a * g a) v =
      f v * delta s g v + delta s f v * g v +
      delta s f v * delta s g v := by
  unfold delta
  noncomm_ring

theorem delta_shifted_product [Ring R] (s : A → A) (f g : A → R) (v : A) :
    delta s (fun a => f a * g a) v =
      shift s f v * delta s g v + delta s f v * g v := by
  unfold delta shift
  noncomm_ring

theorem delta_leibniz_residual [CommRing R] (s : A → A) (f g : A → R) (v : A) :
    delta s (fun a => f a * g a) v -
      (f v * delta s g v + g v * delta s f v) =
      delta s f v * delta s g v := by
  unfold delta
  ring

theorem delta_telescope [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1)-f j)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

def primitive [AddCommGroup R] (g : ℕ → R) (c : R) (n : ℕ) : R :=
  c + ∑ j ∈ Finset.range n, g j

theorem primitive_initial [AddCommGroup R] (g : ℕ → R) (c : R) :
    primitive g c 0 = c := by simp [primitive]

theorem primitive_delta [AddCommGroup R] (g : ℕ → R) (c : R) (n : ℕ) :
    primitive g c (n+1)-primitive g c n = g n := by
  unfold primitive
  rw [Finset.sum_range_succ]
  abel

theorem primitive_unique [AddCommGroup R] (f g : ℕ → R) (c : R)
    (h0 : f 0 = c) (h : ∀ n, f (n+1)-f n = g n) (n : ℕ) :
    f n = primitive g c n := by
  induction n with
  | zero => simpa [primitive] using h0
  | succ n ih =>
    have hstep := h n
    have hp := primitive_delta g c n
    rw [ih] at hstep
    exact sub_left_injective (hstep.trans hp.symm)

theorem primitive_closed_iff [AddCommGroup R] (g : ℕ → R) (c : R) (m : ℕ) :
    primitive g c m = primitive g c 0 ↔
      (∑ j ∈ Finset.range m, g j) = 0 := by
  simp [primitive]

theorem delta_Q_T (v : ℤ × ℤ) : delta T Q v = -2 * Q v :=
  K21_T_change v

theorem delta_Q_P (v : ℤ × ℤ) : delta (fun a => T (T a)) Q v = 0 :=
  K21_P_change v

end DiscreteCalculus

#print axioms delta_product
#print axioms delta_telescope
#print axioms primitive_unique
#print axioms primitive_closed_iff
#print axioms delta_Q_T
#print axioms delta_Q_P


section Drift

def pellPair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => T (T (pellPair n))

def drift (n : ℕ) : ℤ := (pellPair n).1 - 3^n

theorem K19_drift_initial : drift 0 = 0 ∧ drift 1 = 0 ∧ drift 2 = 8 := by
  norm_num [drift,pellPair,T]

theorem K19_drift_step (n : ℕ) :
    drift (n+1) = 3*drift n + 4*(pellPair n).2 := by
  unfold drift
  rw [pellPair, T_square, pow_succ]
  ring

theorem K19_x_recurrence (n : ℕ) :
    (pellPair (n+2)).1 = 6*(pellPair (n+1)).1 - (pellPair n).1 := by
  change (T (T (T (T (pellPair n))))).1 =
    6*(T (T (pellPair n))).1 - (pellPair n).1
  simp only [T]
  ring

theorem K19_drift_recurrence (n : ℕ) :
    drift (n+2) = 6*drift (n+1)-drift n+8*3^n := by
  unfold drift
  rw [K19_x_recurrence]
  simp only [pow_succ]
  ring

end Drift

section PeriodicPrimitive

variable {R : Type*} [AddCommGroup R]

theorem primitive_periodic (g : ℕ → R) (c : R) (m : ℕ)
    (hg : ∀ n, g (n+m) = g n)
    (hz : (∑ j ∈ Finset.range m, g j) = 0) :
    ∀ n, primitive g c (n+m) = primitive g c n := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.zero_add] using (primitive_closed_iff g c m).mpr hz
  | succ n ih =>
    have h1 := primitive_delta g c (n+m)
    have h2 := primitive_delta g c n
    rw [hg n, ih] at h1
    have he := sub_left_injective (h1.trans h2.symm)
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using he

theorem periodic_primitive_iff (g : ℕ → R) (m : ℕ)
    (hg : ∀ n, g (n+m) = g n) :
    (∃ f : ℕ → R, (∀ n, f (n+1)-f n = g n) ∧
      (∀ n, f (n+m) = f n)) ↔
      (∑ j ∈ Finset.range m, g j) = 0 := by
  constructor
  · rintro ⟨f,hf,hp⟩
    have ht := delta_telescope f m
    simp only [hf] at ht
    have h0 : f m = f 0 := by simpa only [Nat.zero_add] using hp 0
    rw [h0, sub_self] at ht
    exact ht
  · intro hz
    exact ⟨primitive g 0, primitive_delta g 0, primitive_periodic g 0 m hg hz⟩

end PeriodicPrimitive

#print axioms K19_drift_recurrence
#print axioms periodic_primitive_iff


section K22Positive
open Polynomial

noncomputable def newtonPoly : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => newtonPoly n * (X-C (n : ℚ))

theorem newton_monic (n : ℕ) : (newtonPoly n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact ih.mul (monic_X_sub_C _)

theorem newton_degree (n : ℕ) : (newtonPoly n).degree = n := by
  induction n with
  | zero => simp [newtonPoly]
  | succ n ih =>
    rw [newtonPoly, (monic_X_sub_C (n : ℚ)).degree_mul, degree_X_sub_C, ih]
    simp [Nat.cast_succ, add_comm]

noncomputable def newtonSequence : Polynomial.Sequence ℚ where
  elems' := newtonPoly
  degree_eq' := newton_degree

noncomputable def newtonBasis : Basis ℕ ℚ ℚ[X] :=
  newtonSequence.basis (fun n => by
    change IsUnit (newtonPoly n).leadingCoeff
    rw [(newton_monic n).leadingCoeff]
    exact isUnit_one)

noncomputable def newtonEquiv : ℚ[X] ≃ₗ[ℚ] ℚ[X] :=
  (Polynomial.basisMonomials ℚ).equiv newtonBasis (Equiv.refl ℕ)

theorem newtonEquiv_pow (n : ℕ) : newtonEquiv (X^n) = newtonPoly n := by
  have h := (Polynomial.basisMonomials ℚ).equiv_apply n newtonBasis (Equiv.refl ℕ)
  simpa [newtonEquiv, newtonBasis, newtonSequence, monomial_one_right_eq_X_pow] using h

noncomputable def polyDelta (p : ℚ[X]) : ℚ[X] := p.comp (X+1)-p

theorem newton_shift (n : ℕ) :
    (newtonPoly (n+1)).comp (X+1) = (X+1)*newtonPoly n := by
  induction n with
  | zero => simp [newtonPoly]
  | succ n ih =>
    rw [newtonPoly, mul_comp, ih]
    simp only [sub_comp, X_comp, C_comp, Nat.cast_succ, map_add, map_one, add_comp, one_comp]
    rw [newtonPoly]
    ring

theorem newton_difference (n : ℕ) :
    polyDelta (newtonPoly (n+1)) = (n+1 : ℚ) • newtonPoly n := by
  unfold polyDelta
  rw [newton_shift, newtonPoly, smul_eq_C_mul, map_add, map_one]
  ring

noncomputable def polyDeltaLinear : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun := polyDelta
  map_add' := by
    intro p q
    unfold polyDelta
    rw [add_comp]
    abel
  map_smul' := by
    intro c p
    simp [polyDelta, smul_comp, smul_sub]

noncomputable def derivativeLinear : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun := derivative
  map_add' := fun _ _ => derivative_add
  map_smul' := derivative_smul

theorem newton_intertwines (p : ℚ[X]) :
    polyDelta (newtonEquiv p) = newtonEquiv (derivative p) := by
  have h : polyDeltaLinear.comp newtonEquiv.toLinearMap =
      newtonEquiv.toLinearMap.comp derivativeLinear := by
    apply (Polynomial.basisMonomials ℚ).ext
    intro n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      Polynomial.coe_basisMonomials, monomial_one_right_eq_X_pow]
    change polyDelta (newtonEquiv (X^n)) = newtonEquiv (derivative (X^n))
    cases n with
    | zero =>
      have h0 := newtonEquiv_pow 0
      simp only [pow_zero, newtonPoly] at h0
      simp [h0, polyDelta]
    | succ n =>
      rw [newtonEquiv_pow, newton_difference, derivative_X_pow_succ]
      rw [← smul_eq_C_mul, map_smul, newtonEquiv_pow]
  exact LinearMap.congr_fun h p

noncomputable def starNewton (f g : ℚ[X]) : ℚ[X] :=
  newtonEquiv (newtonEquiv.symm f * newtonEquiv.symm g)

theorem starNewton_comm (f g : ℚ[X]) : starNewton f g = starNewton g f := by
  unfold starNewton
  rw [mul_comm]

theorem starNewton_assoc (f g h : ℚ[X]) :
    starNewton (starNewton f g) h = starNewton f (starNewton g h) := by
  simp [starNewton, mul_assoc]

theorem starNewton_leibniz (f g : ℚ[X]) :
    polyDelta (starNewton f g) =
      starNewton (polyDelta f) g + starNewton f (polyDelta g) := by
  have hf : polyDelta f = newtonEquiv (derivative (newtonEquiv.symm f)) := by
    simpa using newton_intertwines (newtonEquiv.symm f)
  have hg : polyDelta g = newtonEquiv (derivative (newtonEquiv.symm g)) := by
    simpa using newton_intertwines (newtonEquiv.symm g)
  unfold starNewton
  rw [newton_intertwines, derivative_mul, map_add, hf, hg]
  simp

end K22Positive

#print axioms newtonEquiv_pow
#print axioms newton_intertwines
#print axioms starNewton_leibniz


section K22StarLaws
open Polynomial

theorem newtonEquiv_one : newtonEquiv 1 = 1 := by
  simpa [newtonPoly] using newtonEquiv_pow 0

theorem starNewton_one_left (f : ℚ[X]) : starNewton 1 f = f := by
  have h : newtonEquiv.symm 1 = 1 := by
    apply newtonEquiv.injective
    simp [newtonEquiv_one]
  simp [starNewton, h]

theorem starNewton_one_right (f : ℚ[X]) : starNewton f 1 = f := by
  rw [starNewton_comm, starNewton_one_left]

theorem starNewton_add_left (f g h : ℚ[X]) :
    starNewton (f+g) h = starNewton f h + starNewton g h := by
  simp [starNewton, add_mul]

theorem starNewton_add_right (f g h : ℚ[X]) :
    starNewton f (g+h) = starNewton f g + starNewton f h := by
  simp [starNewton, mul_add]

theorem starNewton_basis (m n : ℕ) :
    starNewton (newtonPoly m) (newtonPoly n) = newtonPoly (m+n) := by
  rw [← newtonEquiv_pow m, ← newtonEquiv_pow n,
    ← newtonEquiv_pow (m+n)]
  simp [starNewton, pow_add]

theorem starNewton_square_X : starNewton (X : ℚ[X]) X = X^2-X := by
  have h1 : newtonPoly 1 = (X : ℚ[X]) := by simp [newtonPoly]
  have h2 := starNewton_basis 1 1
  rw [h1] at h2
  calc
    starNewton X X = newtonPoly 2 := h2
    _ = X^2-X := by
      norm_num [newtonPoly]
      ring

end K22StarLaws

#print axioms starNewton_basis
#print axioms starNewton_square_X
#print axioms starNewton_add_left
#print axioms starNewton_one_left


section W0
variable {R : Type*} [AddGroup R]

def centralCycle (m : ℕ) (f : ZMod m → R) (j : ZMod m) : R :=
  f (j+1)-f (j-1)

theorem W0_kernel_iff (m : ℕ) (f : ZMod m → R) :
    (∀ j, centralCycle m f j = 0) ↔ (∀ j, f (j+2) = f j) := by
  constructor
  · intro h j
    have hh := sub_eq_zero.mp (h (j+1))
    change f (j+1+1) = f (j+1-1) at hh
    simpa [add_assoc, ← one_add_one_eq_two] using hh
  · intro h j
    have hh := h (j-1)
    have he : j-1+2 = j+1 := by ring
    rw [he] at hh
    exact sub_eq_zero.mpr hh

theorem W0_period_two (m : ℕ) (f : ZMod m → R)
    (h : ∀ j, centralCycle m f j = 0) (k : ℕ) (j : ZMod m) :
    f (j+2*(k : ZMod m)) = f j := by
  have hp := (W0_kernel_iff m f).mp h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    have he : j+2*((k : ZMod m)+1) = (j+2*(k : ZMod m))+2 := by ring
    rw [he, hp, ih]

theorem W0_odd_constant (k : ℕ) (f : ZMod (2*k+1) → R)
    (h : ∀ j, centralCycle (2*k+1) f j = 0) :
    ∀ j, f j = f 0 := by
  have hstep : ∀ j, f (j+1) = f j := by
    intro j
    have hh := W0_period_two (2*k+1) f h (k+1) j
    have he : (2 : ZMod (2*k+1)) * ((k+1 : ℕ) : ZMod (2*k+1)) = 1 := by
      have hz : ((2*k+1 : ℕ) : ZMod (2*k+1)) = 0 := ZMod.natCast_self _
      push_cast at hz ⊢
      linear_combination hz
    simpa only [he] using hh
  have hn : ∀ n : ℕ, f (n : ZMod (2*k+1)) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  intro j
  have hh := hn j.val
  simpa using hh

end W0

#print axioms W0_kernel_iff
#print axioms W0_period_two
#print axioms W0_odd_constant


section W0Even

variable {R : Type*} [AddGroup R]

theorem W0_even_classification (k : ℕ) [NeZero (2*k)]
    (f : ZMod (2*k) → R)
    (h : ∀ j, centralCycle (2*k) f j = 0) (j : ZMod (2*k)) :
    f j = if j.val % 2 = 0 then f 0 else f 1 := by
  have hn := W0_period_two (2*k) f h (j.val / 2)
  have hj : j.val = 2*(j.val/2) + j.val%2 := by omega
  have hc : ((j.val : ℕ) : ZMod (2*k)) = j := ZMod.natCast_zmod_val j
  by_cases hp : j.val % 2 = 0
  · rw [if_pos hp]
    have he : j = 0 + 2*((j.val/2 : ℕ) : ZMod (2*k)) := by
      calc
        j = (j.val : ZMod (2*k)) := hc.symm
        _ = 0 + 2*((j.val/2 : ℕ) : ZMod (2*k)) := by
          have hn : j.val = 0 + 2*(j.val/2) := by omega
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
            congrArg (fun t : ℕ => (t : ZMod (2*k))) hn
    rw [he, hn 0]
  · rw [if_neg hp]
    have he : j = 1 + 2*((j.val/2 : ℕ) : ZMod (2*k)) := by
      calc
        j = (j.val : ZMod (2*k)) := hc.symm
        _ = 1 + 2*((j.val/2 : ℕ) : ZMod (2*k)) := by
          have hn : j.val = 1 + 2*(j.val/2) := by omega
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
            congrArg (fun t : ℕ => (t : ZMod (2*k))) hn
    rw [he, hn 1]

end W0Even

#print axioms W0_even_classification


section W0Structure

variable {F : Type*} [Field F]

def centralLinear (m : ℕ) : (ZMod m → F) →ₗ[F] (ZMod m → F) where
  toFun := centralCycle m
  map_add' := by
    intro f g
    funext j
    change (f (j+1)+g (j+1))-(f (j-1)+g (j-1)) = _
    change _ = (f (j+1)-f (j-1))+(g (j+1)-g (j-1))
    abel
  map_smul' := by
    intro c f
    funext j
    change c*f (j+1)-c*f (j-1) = c*(f (j+1)-f (j-1))
    ring

theorem W0_mem_kernel (m : ℕ) (f : ZMod m → F) :
    f ∈ (LinearMap.ker (centralLinear (F := F) m)) ↔
      ∀ j, centralCycle m f j = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

noncomputable def W0_odd_equiv (k : ℕ) :
    (LinearMap.ker (centralLinear (F := F) (2*k+1))) ≃ₗ[F] F where
  toFun f := f.val 0
  invFun a := ⟨fun _ => a, (W0_mem_kernel _ _).mpr (fun _ => sub_self a)⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    exact (W0_odd_constant k f.val ((W0_mem_kernel _ _).mp f.property) j).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem W0_odd_dim (k : ℕ) :
    Module.finrank F (LinearMap.ker (centralLinear (F := F) (2*k+1))) = 1 := by
  rw [LinearEquiv.finrank_eq (W0_odd_equiv (F := F) k), Module.finrank_self]

end W0Structure

#print axioms W0_odd_equiv
#print axioms W0_odd_dim


section W0EvenStructure

variable {F : Type*} [Field F]

def W0_parity (k : ℕ) (j : ZMod (2*k)) : ZMod 2 :=
  (j.val : ZMod 2)

theorem W0_parity_cast (k n : ℕ) [NeZero (2*k)] :
    W0_parity k (n : ZMod (2*k)) = (n : ZMod 2) := by
  unfold W0_parity
  rw [ZMod.val_natCast]
  have hd : 2 ∣ 2*k := ⟨k, rfl⟩
  have he : n % (2*k) % 2 = n % 2 := Nat.mod_mod_of_dvd n hd
  calc
    ((n % (2*k) : ℕ) : ZMod 2) = ((n % (2*k) % 2 : ℕ) : ZMod 2) := by
      exact (ZMod.natCast_mod _ 2).symm
    _ = ((n % 2 : ℕ) : ZMod 2) := by rw [he]
    _ = (n : ZMod 2) := by exact ZMod.natCast_mod _ 2

theorem W0_parity_step (k : ℕ) [NeZero (2*k)] (j : ZMod (2*k)) :
    W0_parity k (j+2) = W0_parity k j := by
  calc
    W0_parity k (j+2) =
        W0_parity k ((j.val+2 : ℕ) : ZMod (2*k)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          norm_num
    _ = ((j.val+2 : ℕ) : ZMod 2) := W0_parity_cast k _
    _ = W0_parity k j := by
      unfold W0_parity
      rw [Nat.cast_add]
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [show ((2 : ℕ) : ZMod 2) = 0 from hz, add_zero]

def W0_even_vector (k : ℕ) (ab : F × F) (j : ZMod (2*k)) : F :=
  if W0_parity k j = 0 then ab.1 else ab.2

theorem W0_even_vector_kernel (k : ℕ) [NeZero (2*k)] (ab : F × F) :
    W0_even_vector k ab ∈ (LinearMap.ker (centralLinear (F := F) (2*k))) := by
  apply (W0_mem_kernel _ _).mpr
  apply (W0_kernel_iff _ _).mpr
  intro j
  unfold W0_even_vector
  rw [W0_parity_step]

theorem W0_parity_zero_iff (k : ℕ) (j : ZMod (2*k)) :
    W0_parity k j = 0 ↔ j.val % 2 = 0 := by
  unfold W0_parity
  constructor
  · intro h
    have hh := congrArg (ZMod.val : ZMod 2 → ℕ) h
    simpa [ZMod.val_natCast] using hh
  · intro h
    apply ZMod.val_injective 2
    simpa [ZMod.val_natCast] using h

noncomputable def W0_even_equiv (k : ℕ) [NeZero (2*k)] :
    (LinearMap.ker (centralLinear (F := F) (2*k))) ≃ₗ[F] (F × F) where
  toFun f := (f.val 0, f.val 1)
  invFun ab := ⟨W0_even_vector k ab, W0_even_vector_kernel k ab⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    change (if W0_parity k j = 0 then f.val 0 else f.val 1) = f.val j
    have hh := W0_even_classification k f.val ((W0_mem_kernel _ _).mp f.property) j
    by_cases hp : W0_parity k j = 0
    · have h := (W0_parity_zero_iff k j).mp hp
      simpa only [if_pos hp, if_pos h] using hh.symm
    · have h : ¬ j.val % 2 = 0 := fun h => hp ((W0_parity_zero_iff k j).mpr h)
      simpa only [if_neg hp, if_neg h] using hh.symm
  right_inv ab := by
    apply Prod.ext
    · change W0_even_vector k ab 0 = ab.1
      unfold W0_even_vector
      have hh := W0_parity_cast k 0
      simp at hh
      simp [hh]
    · change W0_even_vector k ab 1 = ab.2
      unfold W0_even_vector
      have hh := W0_parity_cast k 1
      simp at hh
      simp [hh]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem W0_even_dim (k : ℕ) [NeZero (2*k)] :
    Module.finrank F (LinearMap.ker (centralLinear (F := F) (2*k))) = 2 := by
  rw [LinearEquiv.finrank_eq (W0_even_equiv (F := F) k), Module.finrank_prod,
    Module.finrank_self]

end W0EvenStructure

#print axioms W0_even_equiv
#print axioms W0_even_dim


section Descent

theorem descent_iff {C D : Type*} (p : C → D) (L : C → C)
    (hp : Function.Surjective p) :
    (∃ M : D → D, ∀ x, M (p x) = p (L x)) ↔
      (∀ x y, p x = p y → p (L x) = p (L y)) := by
  constructor
  · rintro ⟨M,hM⟩ x y h
    rw [← hM x, ← hM y, h]
  · intro h
    classical
    choose i hi using hp
    refine ⟨fun d => p (L (i d)), ?_⟩
    intro x
    exact h (i (p x)) x (hi (p x))

theorem linear_fiber_iff {F C D : Type*} [Field F]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
    (p : C →ₗ[F] D) (L : C →ₗ[F] C) :
    (∀ x y, p x = p y → p (L x) = p (L y)) ↔
      (∀ x, p x = 0 → p (L x) = 0) := by
  constructor
  · intro h x hx
    simpa using h x 0 (by simpa using hx)
  · intro h x y he
    have hz : p (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hh := h (x-y) hz
    rw [map_sub, map_sub] at hh
    exact sub_eq_zero.mp hh

end Descent

section W1
open Polynomial
variable {F : Type*} [Field F]

def sampleMap {m : ℕ} (nodes : Fin m → F) (f : F[X]) : Fin m → F :=
  fun j => f.eval (nodes j)

theorem W1_no_descent_of_witness {m : ℕ} (nodes : Fin m → F)
    (h : F[X]) (hz : sampleMap nodes h = sampleMap nodes 0)
    (hd : sampleMap nodes (derivative h) ≠ sampleMap nodes 0) :
    ¬ ∃ M : (Fin m → F) → (Fin m → F),
      ∀ f : F[X], M (sampleMap nodes f) = sampleMap nodes (derivative f) := by
  rintro ⟨M,hM⟩
  apply hd
  calc
    sampleMap nodes (derivative h) = M (sampleMap nodes h) := (hM h).symm
    _ = M (sampleMap nodes 0) := congrArg M hz
    _ = sampleMap nodes 0 := by simpa only [derivative_zero] using hM 0

theorem W1_single_node {a : F} :
    ¬ ∃ M : F → F, ∀ f : F[X], M (f.eval a) = (derivative f).eval a := by
  rintro ⟨M,hM⟩
  have h0 := hM 0
  have h1 := hM (X-C a)
  simp at h0 h1
  exact one_ne_zero (h1.symm.trans h0)

end W1

#print axioms descent_iff
#print axioms linear_fiber_iff
#print axioms W1_no_descent_of_witness
#print axioms W1_single_node


section W1Nodal
open Polynomial
variable {F : Type*} [Field F]

noncomputable def nodal {m : ℕ} (nodes : Fin m → F) : F[X] :=
  ∏ j : Fin m, (X-C (nodes j))

theorem W1_nodal_eval {m : ℕ} (nodes : Fin m → F) (j : Fin m) :
    (nodal nodes).eval (nodes j) = 0 := by
  classical
  unfold nodal
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => X-C (nodes i))
    (Finset.mem_univ j)]
  simp

theorem W1_nodal_derivative_eval {m : ℕ} (nodes : Fin m → F) (j : Fin m) :
    (derivative (nodal nodes)).eval (nodes j) =
      ∏ i ∈ Finset.univ.erase j, (nodes j-nodes i) := by
  classical
  unfold nodal
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => X-C (nodes i))
    (Finset.mem_univ j)]
  simp [derivative_mul, derivative_sub, eval_prod]

theorem W1_nodal_derivative_ne_zero {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (j : Fin m) :
    (derivative (nodal nodes)).eval (nodes j) ≠ 0 := by
  rw [W1_nodal_derivative_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi'
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hi').1 (hi he).symm)

theorem W1_no_descent {m : ℕ} (nodes : Fin m → F)
    (hm : 0 < m) (hi : Function.Injective nodes) :
    ¬ ∃ M : (Fin m → F) → (Fin m → F),
      ∀ f : F[X], M (sampleMap nodes f) = sampleMap nodes (derivative f) := by
  apply W1_no_descent_of_witness nodes (nodal nodes)
  · funext j
    exact (W1_nodal_eval nodes j).trans (eval_zero).symm
  · intro h
    let j : Fin m := ⟨0,hm⟩
    have hh := congrFun h j
    exact W1_nodal_derivative_ne_zero nodes hi j (by simpa [sampleMap] using hh)

theorem W1_residual {m : ℕ} (nodes : Fin m → F)
    (r q : F[X]) (j : Fin m) :
    (derivative (r+nodal nodes*q)).eval (nodes j) =
      (derivative r).eval (nodes j) +
      (derivative (nodal nodes)).eval (nodes j)*q.eval (nodes j) := by
  simp [derivative_add, derivative_mul, W1_nodal_eval]

end W1Nodal

#print axioms W1_nodal_eval
#print axioms W1_nodal_derivative_ne_zero
#print axioms W1_no_descent
#print axioms W1_residual


section W1Interpolation
open Polynomial
variable {F : Type*} [Field F]

noncomputable def sampleInsert {m : ℕ} (nodes : Fin m → F)
    (a : Fin m → F) : F[X] :=
  Lagrange.interpolate Finset.univ nodes a

theorem W1_sample_section {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a : Fin m → F) :
    sampleMap nodes (sampleInsert nodes a) = a := by
  funext j
  exact Lagrange.eval_interpolate_at_node a hi.injOn (Finset.mem_univ j)

theorem W1_insert_degree {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a : Fin m → F) :
    (sampleInsert nodes a).degree < m := by
  simpa [sampleInsert] using
    (Lagrange.degree_interpolate_lt a (s := Finset.univ) hi.injOn)

theorem W1_reconstruct {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (f : F[X]) (hf : f.degree < m) :
    sampleInsert nodes (sampleMap nodes f) = f := by
  have hd : f.degree < (Finset.univ : Finset (Fin m)).card := by simpa using hf
  exact (Lagrange.eq_interpolate hi.injOn hd).symm

noncomputable def sampleDerivative {m : ℕ} (nodes : Fin m → F)
    (a : Fin m → F) : Fin m → F :=
  sampleMap nodes (derivative (sampleInsert nodes a))

theorem W1_restricted_descent {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (f : F[X]) (hf : f.degree < m) :
    sampleDerivative nodes (sampleMap nodes f) = sampleMap nodes (derivative f) := by
  unfold sampleDerivative
  rw [W1_reconstruct nodes hi f hf]

theorem W1_arbitrary_derivative {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (b : Fin m → F) :
    ∃ f : F[X], sampleMap nodes f = 0 ∧
      sampleMap nodes (derivative f) = b := by
  let a : Fin m → F := fun j => b j / (derivative (nodal nodes)).eval (nodes j)
  let q := sampleInsert nodes a
  have hq := W1_sample_section nodes hi a
  refine ⟨nodal nodes*q, ?_, ?_⟩
  · funext j
    simp [sampleMap, W1_nodal_eval]
  · funext j
    have hj : q.eval (nodes j) = a j := congrFun hq j
    have hn := W1_nodal_derivative_ne_zero nodes hi j
    simp only [sampleMap, derivative_mul, eval_add, eval_mul, W1_nodal_eval,
      zero_mul, add_zero, hj]
    dsimp [a]
    field_simp

end W1Interpolation

#print axioms W1_sample_section
#print axioms W1_reconstruct
#print axioms W1_restricted_descent
#print axioms W1_arbitrary_derivative


section W1Full
open Polynomial
variable {F : Type*} [Field F]

theorem W1_nodal_monic {m : ℕ} (nodes : Fin m → F) :
    (nodal nodes).Monic := by
  exact Lagrange.nodal_monic

theorem W1_nodal_degree {m : ℕ} (nodes : Fin m → F) :
    (nodal nodes).degree = m := by
  change (Lagrange.nodal Finset.univ nodes).degree = _
  simp

theorem W1_kernel_dvd {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (f : F[X]) :
    sampleMap nodes f = 0 ↔ nodal nodes ∣ f := by
  constructor
  · intro hf
    let r := f %ₘ nodal nodes
    have hr : r.degree < m := by
      change (f %ₘ nodal nodes).degree < _
      rw [← W1_nodal_degree nodes]
      exact degree_modByMonic_lt f (W1_nodal_monic nodes)
    have hz : sampleMap nodes r = 0 := by
      funext j
      have hj : f.eval (nodes j) = 0 := congrFun hf j
      change r.eval (nodes j) = 0
      dsimp [r]
      rw [modByMonic_eq_sub_mul_div f (W1_nodal_monic nodes)]
      simp [hj, W1_nodal_eval]
    have hzero : r = 0 := by
      rw [← W1_reconstruct nodes hi r hr, hz]
      simp [sampleInsert]
    exact (modByMonic_eq_zero_iff_dvd (W1_nodal_monic nodes)).mp hzero
  · rintro ⟨q,rfl⟩
    funext j
    simp [sampleMap, W1_nodal_eval]

theorem W1_joint_register {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a b : Fin m → F) :
    ∃ f : F[X], sampleMap nodes f = a ∧
      sampleMap nodes (derivative f) = b := by
  let r := sampleInsert nodes a
  obtain ⟨g,hg,hgd⟩ := W1_arbitrary_derivative nodes hi
    (b-sampleMap nodes (derivative r))
  refine ⟨r+g, ?_, ?_⟩
  · funext j
    have hr := congrFun (W1_sample_section nodes hi a) j
    have hz := congrFun hg j
    change r.eval (nodes j) = a j at hr
    change g.eval (nodes j) = 0 at hz
    simp [sampleMap, hr, hz]
  · funext j
    have hh := congrFun hgd j
    change (derivative g).eval (nodes j) =
      b j-(derivative r).eval (nodes j) at hh
    simp [sampleMap, derivative_add, hh]

end W1Full

#print axioms W1_kernel_dvd
#print axioms W1_joint_register


section W1JointKernel
open Polynomial
variable {F : Type*} [Field F]

theorem W1_joint_kernel {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (f : F[X]) :
    (sampleMap nodes f = 0 ∧ sampleMap nodes (derivative f) = 0) ↔
      (nodal nodes)^2 ∣ f := by
  constructor
  · rintro ⟨hf,hd⟩
    obtain ⟨q,rfl⟩ := (W1_kernel_dvd nodes hi f).mp hf
    have hq : sampleMap nodes q = 0 := by
      funext j
      have hh := congrFun hd j
      change (derivative (nodal nodes*q)).eval (nodes j) = 0 at hh
      rw [derivative_mul, eval_add, eval_mul, eval_mul,
        W1_nodal_eval, zero_mul, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (W1_nodal_derivative_ne_zero nodes hi j)
    obtain ⟨r,hr⟩ := (W1_kernel_dvd nodes hi q).mp hq
    refine ⟨r, ?_⟩
    rw [hr, pow_two, mul_assoc]
  · rintro ⟨q,rfl⟩
    constructor
    · funext j
      simp [sampleMap, pow_two, W1_nodal_eval]
    · funext j
      simp [sampleMap, pow_two, derivative_mul, W1_nodal_eval]

noncomputable def jointInsert {m : ℕ} (nodes : Fin m → F)
    (a b : Fin m → F) : F[X] :=
  let r := sampleInsert nodes a
  r + nodal nodes * sampleInsert nodes
    (fun j => (b j - (derivative r).eval (nodes j)) /
      (derivative (nodal nodes)).eval (nodes j))

theorem W1_joint_insert_values {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a b : Fin m → F) :
    sampleMap nodes (jointInsert nodes a b) = a := by
  funext j
  have hr := congrFun (W1_sample_section nodes hi a) j
  change (sampleInsert nodes a).eval (nodes j) = a j at hr
  simp [sampleMap, jointInsert, W1_nodal_eval, hr]

theorem W1_joint_insert_derivatives {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a b : Fin m → F) :
    sampleMap nodes (derivative (jointInsert nodes a b)) = b := by
  funext j
  let r := sampleInsert nodes a
  let c : Fin m → F := fun i =>
    (b i - (derivative r).eval (nodes i)) /
      (derivative (nodal nodes)).eval (nodes i)
  have hc := congrFun (W1_sample_section nodes hi c) j
  change (sampleInsert nodes c).eval (nodes j) = c j at hc
  change (derivative (r+nodal nodes*sampleInsert nodes c)).eval (nodes j) = b j
  rw [W1_residual, hc]
  dsimp [c]
  have hn := W1_nodal_derivative_ne_zero nodes hi j
  field_simp

theorem W1_joint_insert_degree {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a b : Fin m → F) :
    (jointInsert nodes a b).degree < (2*m : ℕ) := by
  let r := sampleInsert nodes a
  let c : Fin m → F := fun i =>
    (b i - (derivative r).eval (nodes i)) /
      (derivative (nodal nodes)).eval (nodes i)
  change (r + nodal nodes * sampleInsert nodes c).degree < _
  have hr := W1_insert_degree nodes hi a
  have hc := W1_insert_degree nodes hi c
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact hr.trans_le (by exact_mod_cast (show m ≤ 2*m by omega))
  · rw [degree_mul, W1_nodal_degree]
    cases hd : (sampleInsert nodes c).degree with
    | bot =>
      rw [WithBot.add_bot]
      exact WithBot.bot_lt_coe _
    | coe d =>
      have hh : (d : WithBot ℕ) < (m : WithBot ℕ) := by simpa only [hd] using hc
      have hn : d < m := WithBot.coe_lt_coe.mp hh
      change ((m+d : ℕ) : WithBot ℕ) < ((2*m : ℕ) : WithBot ℕ)
      have hnat : m+d < 2*m := by omega
      exact WithBot.coe_lt_coe.mpr hnat

end W1JointKernel

#print axioms W1_joint_kernel
#print axioms W1_joint_insert_values
#print axioms W1_joint_insert_derivatives
#print axioms W1_joint_insert_degree


section W2

def bandProject (K : ℤ) (j : ℤ) : Option ℤ :=
  if -K ≤ j ∧ j ≤ K then some j else none

def bandMul (K : ℤ) (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | some i, some j => bandProject K (i+j)
  | _, _ => none

theorem W2_left_bracket (K : ℤ) (hK : 0 < K) :
    bandMul K (bandMul K (some K) (some K)) (some (-K)) = none := by
  have h : ¬ (-K ≤ K+K ∧ K+K ≤ K) := by omega
  simp [bandMul, bandProject, show ¬ K ≤ 0 by omega]

theorem W2_right_bracket (K : ℤ) (hK : 0 < K) :
    bandMul K (some K) (bandMul K (some K) (some (-K))) = some K := by
  have h0 : -K ≤ 0 ∧ (0 : ℤ) ≤ K := by omega
  have h1 : -K ≤ K := by omega
  simp [bandMul, bandProject, h0, h1]

theorem W2_not_associative (K : ℤ) (hK : 0 < K) :
    ¬ ∀ a b c : Option ℤ,
      bandMul K (bandMul K a b) c = bandMul K a (bandMul K b c) := by
  intro h
  have hh := h (some K) (some K) (some (-K))
  rw [W2_left_bracket K hK, W2_right_bracket K hK] at hh
  contradiction

theorem W2_closed_multiples (S : Finset ℤ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S)
    (x : ℤ) (hx : x ∈ S) (n : ℕ) :
    ((n : ℤ)+1)*x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hh := h (((n : ℤ)+1)*x) ih x hx
    convert hh using 1
    push_cast
    ring

end W2

#print axioms W2_not_associative
#print axioms W2_closed_multiples


section W2General
variable {F A : Type*} [Field F] [Ring A] [Module F A]

theorem W2_associator_residual (P : A →ₗ[F] A) (a b c : A) :
    P (P (a*b)*c) - P (a*P (b*c)) =
      P (a*(b*c-P (b*c))) - P ((a*b-P (a*b))*c) := by
  simp only [mul_sub, sub_mul, map_sub, mul_assoc]
  abel

theorem W2_finite_closed (S : Finset ℤ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) :
    ∀ x ∈ S, x = 0 := by
  intro x hx
  by_contra hn
  let g : ℕ → ↥S := fun n => ⟨((n : ℤ)+1)*x, W2_closed_multiples S h x hx n⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : ((a : ℤ)+1)*x = ((b : ℤ)+1)*x := congrArg Subtype.val hab
    have hh := mul_right_cancel₀ hn he
    omega
  letI : Finite ℕ := Finite.of_injective g hg
  exact not_finite ℕ

end W2General

section W0Unified
variable {F : Type*} [Field F]

theorem W0_dimension_gcd (m : ℕ) [NeZero m] :
    Module.finrank F (LinearMap.ker (centralLinear (F := F) m)) = Nat.gcd 2 m := by
  have hm : m ≠ 0 := NeZero.ne m
  have he : (∃ k : ℕ, m = 2*k) ∨ (∃ k : ℕ, m = 2*k+1) := by
    rcases (show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega) with h | h
    · exact Or.inl ⟨m/2,h⟩
    · exact Or.inr ⟨m/2,h⟩
  rcases he with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [W0_even_dim, Nat.gcd_rec]
    have hr : (2*k)%2 = 0 := by omega
    rw [hr]
    simp
  · rw [W0_odd_dim, Nat.gcd_rec]
    have hr : (2*k+1)%2 = 1 := by omega
    rw [hr]
    simp

end W0Unified

#print axioms W2_associator_residual
#print axioms W2_finite_closed
#print axioms W0_dimension_gcd


section W2Laurent
variable {F : Type*} [Field F]

noncomputable def laurentMode (j : ℤ) : AddMonoidAlgebra F ℤ :=
  Finsupp.single j 1

def laurentProject (K : ℤ) (a : AddMonoidAlgebra F ℤ) :
    AddMonoidAlgebra F ℤ :=
  a.filter (fun j => -K ≤ j ∧ j ≤ K)

noncomputable def laurentBandMul (K : ℤ)
    (a b : AddMonoidAlgebra F ℤ) : AddMonoidAlgebra F ℤ :=
  laurentProject K (a*b)

theorem W2_mode_mul (i j : ℤ) :
    laurentMode (F := F) i * laurentMode j = laurentMode (i+j) := by
  unfold laurentMode
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

theorem W2_project_inside (K j : ℤ) (h : -K ≤ j ∧ j ≤ K) :
    laurentProject K (laurentMode (F := F) j) = laurentMode j := by
  unfold laurentProject laurentMode
  exact Finsupp.filter_single_of_pos (p := fun j : ℤ => -K ≤ j ∧ j ≤ K) h

theorem W2_project_outside (K j : ℤ) (h : ¬ (-K ≤ j ∧ j ≤ K)) :
    laurentProject K (laurentMode (F := F) j) = 0 := by
  unfold laurentProject laurentMode
  exact Finsupp.filter_single_of_neg (p := fun j : ℤ => -K ≤ j ∧ j ≤ K) h

theorem W2_project_idempotent (K : ℤ) (a : AddMonoidAlgebra F ℤ) :
    laurentProject K (laurentProject K a) = laurentProject K a := by
  ext j
  simp only [laurentProject, Finsupp.filter_apply]
  split <;> simp_all

theorem W2_project_add (K : ℤ) (a b : AddMonoidAlgebra F ℤ) :
    laurentProject K (a+b) = laurentProject K a + laurentProject K b := by
  exact Finsupp.filter_add

theorem W2_project_smul (K : ℤ) (r : F) (a : AddMonoidAlgebra F ℤ) :
    laurentProject K (r • a) = r • laurentProject K a := by
  ext j
  change (if -K ≤ j ∧ j ≤ K then r • a j else 0) =
    r • (if -K ≤ j ∧ j ≤ K then a j else 0)
  by_cases h : -K ≤ j ∧ j ≤ K
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, smul_zero]

theorem W2_band_add_left (K : ℤ) (a b c : AddMonoidAlgebra F ℤ) :
    laurentBandMul K (a+b) c = laurentBandMul K a c + laurentBandMul K b c := by
  unfold laurentBandMul
  rw [add_mul, W2_project_add]

theorem W2_band_add_right (K : ℤ) (a b c : AddMonoidAlgebra F ℤ) :
    laurentBandMul K a (b+c) = laurentBandMul K a b + laurentBandMul K a c := by
  unfold laurentBandMul
  rw [mul_add, W2_project_add]

theorem W2_band_comm (K : ℤ) (a b : AddMonoidAlgebra F ℤ) :
    laurentBandMul K a b = laurentBandMul K b a := by
  unfold laurentBandMul
  rw [mul_comm]

theorem W2_laurent_associator (K : ℤ) (hK : 0 < K) :
    laurentBandMul K (laurentBandMul K (laurentMode (F := F) K) (laurentMode K))
      (laurentMode (-K)) -
    laurentBandMul K (laurentMode K)
      (laurentBandMul K (laurentMode K) (laurentMode (-K))) =
    -laurentMode K := by
  have hout : ¬ (-K ≤ K+K ∧ K+K ≤ K) := by omega
  have hzero : -K ≤ K + -K ∧ K + -K ≤ K := by omega
  have hin : -K ≤ K ∧ K ≤ K := by omega
  simp only [laurentBandMul]
  rw [W2_mode_mul, W2_project_outside K _ hout, zero_mul,
    W2_mode_mul, W2_project_inside K _ hzero, W2_mode_mul]
  have he : K+(K+ -K) = K := by omega
  rw [he, W2_project_inside K _ hin]
  have hz : laurentProject K (0 : AddMonoidAlgebra F ℤ) = 0 := by
    ext j
    change (if -K ≤ j ∧ j ≤ K then (0 : F) else 0) = 0
    exact ite_self _
  rw [hz, zero_sub]

theorem W2_cyclic_associative (m : ℕ) (a b c : ZMod m) :
    (a+b)+c = a+(b+c) := add_assoc a b c

end W2Laurent

#print axioms W2_laurent_associator
#print axioms W2_project_idempotent
#print axioms W2_project_smul


section W2Completion
variable {F : Type*} [Field F]

noncomputable def laurentProjectionLinear (K : ℤ) :
    AddMonoidAlgebra F ℤ →ₗ[F] AddMonoidAlgebra F ℤ where
  toFun := laurentProject K
  map_add' := W2_project_add K
  map_smul' := W2_project_smul K

theorem W2_band_smul_left (K : ℤ) (r : F) (a b : AddMonoidAlgebra F ℤ) :
    laurentBandMul K (r • a) b = r • laurentBandMul K a b := by
  unfold laurentBandMul
  rw [smul_mul_assoc, W2_project_smul]

theorem W2_band_smul_right (K : ℤ) (r : F) (a b : AddMonoidAlgebra F ℤ) :
    laurentBandMul K a (r • b) = r • laurentBandMul K a b := by
  unfold laurentBandMul
  rw [mul_smul_comm, W2_project_smul]

theorem W2_band_unit_left (K : ℤ) (a : AddMonoidAlgebra F ℤ)
    (ha : laurentProject K a = a) :
    laurentBandMul K 1 a = a := by
  simpa [laurentBandMul] using ha

theorem W2_band_unit_right (K : ℤ) (a : AddMonoidAlgebra F ℤ)
    (ha : laurentProject K a = a) :
    laurentBandMul K a 1 = a := by
  simpa [laurentBandMul] using ha

theorem W2_band_closed (K : ℤ) (a b : AddMonoidAlgebra F ℤ) :
    laurentProject K (laurentBandMul K a b) = laurentBandMul K a b :=
  W2_project_idempotent K (a*b)

def cyclicIndex (m : ℕ) : ℤ →+ ZMod m where
  toFun j := j
  map_zero' := Int.cast_zero
  map_add' := Int.cast_add

noncomputable def cyclicQuotient (m : ℕ) :
    AddMonoidAlgebra F ℤ →ₐ[F] AddMonoidAlgebra F (ZMod m) :=
  AddMonoidAlgebra.mapDomainAlgHom F F (cyclicIndex m)

theorem W2_cyclic_product (m : ℕ) (a b : AddMonoidAlgebra F ℤ) :
    cyclicQuotient m (a*b) = cyclicQuotient m a * cyclicQuotient m b :=
  map_mul (cyclicQuotient m) a b

theorem W2_cyclic_algebra_assoc (m : ℕ) (a b c : AddMonoidAlgebra F (ZMod m)) :
    (a*b)*c = a*(b*c) := mul_assoc a b c

theorem W2_cyclic_mode_collision (m : ℕ) (j : ℤ) :
    cyclicQuotient m (laurentMode (F := F) (j+(m : ℤ))) =
      cyclicQuotient m (laurentMode j) := by
  have h : cyclicIndex m (j+(m : ℤ)) = cyclicIndex m j := by
    change ((j+(m : ℤ) : ℤ) : ZMod m) = (j : ZMod m)
    simp
  change Finsupp.mapDomain (cyclicIndex m) (Finsupp.single (j+(m : ℤ)) 1) =
    Finsupp.mapDomain (cyclicIndex m) (Finsupp.single j 1)
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, h]

end W2Completion

#print axioms W2_cyclic_mode_collision
#print axioms W2_band_smul_left
#print axioms W2_band_closed


section W3
variable {A : Type*} [DecidableEq A]

def historyEnd (w : List A) : A → ℕ := fun a => w.count a

theorem W3_permutation_invariant (w v : List A) (h : w.Perm v) :
    historyEnd w = historyEnd v := by
  funext a
  exact h.count_eq a

theorem W3_swap_collision (a b : A) :
    historyEnd [a,b] = historyEnd [b,a] := by
  apply W3_permutation_invariant
  exact List.Perm.swap _ _ []

theorem W3_no_history_inverse (a b : A) (h : a ≠ b) :
    ¬ ∃ decode : (A → ℕ) → List A, ∀ w, decode (historyEnd w) = w := by
  rintro ⟨decode,hd⟩
  have hh := congrArg decode (W3_swap_collision a b)
  rw [hd, hd] at hh
  exact h (by simpa using congrArg List.head? hh)

theorem W3_scalar_collision {B : Type*} (E : (A → ℕ) → B) (a b : A) :
    E (historyEnd [a,b]) = E (historyEnd [b,a]) :=
  congrArg E (W3_swap_collision a b)

end W3

#print axioms W3_permutation_invariant
#print axioms W3_no_history_inverse
#print axioms W3_scalar_collision


section W3Gram

def gram6 : Fin 6 → Fin 6 → ℤ :=
  fun i j => (!![4896,4320,2480,3024,2480,2256;
                  4320,4896,2256,2480,3024,2480;
                  2480,2256,4896,4320,2480,3024;
                  3024,2480,4320,4896,2256,2480;
                  2480,3024,2480,2256,4896,4320;
                  2256,2480,3024,2480,4320,4896] : Matrix (Fin 6) (Fin 6) ℤ) i j

def gramEnergy (x : Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6, x i * gram6 i j * x j

def gramHistory (w : List (Fin 6)) : ℤ :=
  gramEnergy (fun j => (historyEnd w j : ℤ))

def gramIncrements : List (Fin 6) → List (Fin 6) → List ℤ
  | _, [] => []
  | pre, i::rest =>
    (gramHistory (pre ++ [i]) - gramHistory pre) ::
      gramIncrements (pre ++ [i]) rest

def historyA : List (Fin 6) := [0,3,4,1,2,5]
def historyB : List (Fin 6) := [3,4,1,2,5,0]

theorem W3_gram_symmetric : ∀ i j, gram6 i j = gram6 j i := by decide
theorem W3_gram_rows : ∀ i : Fin 6, (∑ j : Fin 6, gram6 i j) = 19456 := by decide
theorem W3_gram_total : gramEnergy (fun _ => 1) = 116736 := by decide
theorem W3_histories_distinct : historyA ≠ historyB := by decide
theorem W3_historyA_endpoint : ∀ j, historyEnd historyA j = 1 := by decide
theorem W3_historyB_endpoint : ∀ j, historyEnd historyB j = 1 := by decide
theorem W3_historyA_energy : gramHistory historyA = 116736 := by decide
theorem W3_historyB_energy : gramHistory historyB = 116736 := by decide
theorem W3_historyA_increments :
    gramIncrements [] historyA = [4896,10944,14368,24544,27968,34016] := by decide
theorem W3_historyB_increments :
    gramIncrements [] historyB = [4896,9408,15904,23008,29504,34016] := by decide
theorem W3_history_residual :
    List.zipWith (· - ·) (gramIncrements [] historyA) (gramIncrements [] historyB) =
      [0,1536,-1536,1536,-1536,0] := by decide
theorem W3_permutation_count : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

end W3Gram

#print axioms W3_historyA_increments
#print axioms W3_historyB_increments
#print axioms W3_history_residual
#print axioms W3_permutation_count


section W3Prefix
variable {A : Type*} [DecidableEq A]

def historyStep (a : A) : A → ℤ :=
  fun j => if a = j then 1 else 0

def prefixPath : (A → ℤ) → List A → List (A → ℤ)
  | _, [] => []
  | x, a::w => (x + historyStep a) :: prefixPath (x + historyStep a) w

def pathDifferences : (A → ℤ) → List (A → ℤ) → List (A → ℤ)
  | _, [] => []
  | x, y::ys => (y-x) :: pathDifferences y ys

theorem W3_step_injective : Function.Injective (historyStep (A := A)) := by
  intro a b h
  by_contra hn
  have hh := congrFun h a
  simp [historyStep, Ne.symm hn] at hh

theorem W3_path_differences (w : List A) (x : A → ℤ) :
    pathDifferences x (prefixPath x w) = w.map historyStep := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [prefixPath, pathDifferences, List.map_cons, ih]
    congr 1
    abel

theorem W3_step_list_injective (u v : List A)
    (h : u.map historyStep = v.map historyStep) : u = v := by
  induction u generalizing v with
  | nil => simpa using h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [W3_step_injective h.1, ih v h.2]

theorem W3_prefix_injective (x : A → ℤ) :
    Function.Injective (prefixPath x) := by
  intro u v h
  apply W3_step_list_injective
  rw [← W3_path_differences u x, ← W3_path_differences v x, h]

theorem W3_prefix_reconstruction (x : A → ℤ) :
    ∃ decode : List (A → ℤ) → List A,
      ∀ w : List A, decode (prefixPath x w) = w := by
  classical
  exact ⟨Function.invFun (prefixPath x), Function.leftInverse_invFun (W3_prefix_injective x)⟩

end W3Prefix

section W3Balance

theorem W3_gram_permutation (u v : List (Fin 6)) (h : u.Perm v) :
    gramHistory u = gramHistory v := by
  unfold gramHistory
  rw [W3_permutation_invariant u v h]

theorem W3_gram_telescope (pre w : List (Fin 6)) :
    (gramIncrements pre w).sum = gramHistory (pre ++ w) - gramHistory pre := by
  induction w generalizing pre with
  | nil => simp [gramIncrements]
  | cons a w ih =>
    simp only [gramIncrements, List.sum_cons, ih]
    rw [List.append_assoc]
    simp only [List.singleton_append]
    ring

theorem W3_historyA_balance : (gramIncrements [] historyA).sum = 116736 := by
  rw [W3_historyA_increments]
  decide

theorem W3_historyB_balance : (gramIncrements [] historyB).sum = 116736 := by
  rw [W3_historyB_increments]
  decide

theorem W3_history_residual_balance :
    (List.zipWith (· - ·) (gramIncrements [] historyA) (gramIncrements [] historyB)).sum = 0 := by
  rw [W3_history_residual]
  decide

end W3Balance

#print axioms W3_prefix_injective
#print axioms W3_prefix_reconstruction
#print axioms W3_gram_telescope
#print axioms W3_history_residual_balance


section W4
abbrev Mat4Z := Matrix (Fin 4) (Fin 4) ℤ

def W4_Bx : Mat4Z := !![3,4,0,0;2,3,0,0;0,0,1,0;0,0,0,1]
def W4_By : Mat4Z := !![3,0,4,0;0,1,0,0;2,0,3,0;0,0,0,1]
def W4_Bxi : Mat4Z := !![3,-4,0,0;-2,3,0,0;0,0,1,0;0,0,0,1]
def W4_Byi : Mat4Z := !![3,0,-4,0;0,1,0,0;-2,0,3,0;0,0,0,1]
def W4_J : Mat4Z := !![1,0,0,0;0,-2,0,0;0,0,-2,0;0,0,0,-2]
def W4_C : Mat4Z := !![33,-24,-40,0;20,-15,-24,0;12,-8,-15,0;0,0,0,1]
def W4_N : Mat4Z := W4_C-1

theorem W4_inverse_x : W4_Bx*W4_Bxi=1 ∧ W4_Bxi*W4_Bx=1 := by decide
theorem W4_inverse_y : W4_By*W4_Byi=1 ∧ W4_Byi*W4_By=1 := by decide
theorem W4_isometry_x : W4_Bx.transpose*W4_J*W4_Bx=W4_J := by decide
theorem W4_isometry_y : W4_By.transpose*W4_J*W4_By=W4_J := by decide
theorem W4_commutator : W4_Bx*W4_By*W4_Bxi*W4_Byi=W4_C := by decide
theorem W4_isometry : W4_C.transpose*W4_J*W4_C=W4_J := by decide
theorem W4_nonidentity : W4_C ≠ 1 := by decide
theorem W4_trace : W4_C.trace = (1 : Mat4Z).trace := by decide
theorem W4_trace_value : W4_C.trace = 4 := by
  rw [W4_trace]
  decide
theorem W4_nilpotent_square :
    W4_N*W4_N = !![64,-64,-64,0;32,-32,-32,0;32,-32,-32,0;0,0,0,0] := by decide
theorem W4_square_nonzero : W4_N*W4_N ≠ 0 := by decide
theorem W4_nilpotent_cube : W4_N*W4_N*W4_N = 0 := by decide
theorem W4_trace_no_inverse :
    ¬ ∃ decode : ℤ → Mat4Z, decode W4_C.trace = W4_C ∧
      decode (1 : Mat4Z).trace = 1 := by
  rintro ⟨d,hc,hi⟩
  apply W4_nonidentity
  rw [← hc, ← hi, W4_trace]

end W4

#print axioms W4_commutator
#print axioms W4_isometry
#print axioms W4_nilpotent_cube
#print axioms W4_trace_no_inverse


section W4Spectral
open Polynomial

theorem W4_charpoly : W4_C.charpoly = (X-1)^4 := by
  have hc : W4_C.charmatrix = (!![X-33,24,40,0; -20,X+15,24,0; -12,8,X+15,0;0,0,0,X-1] : Matrix (Fin 4) (Fin 4) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, W4_C]
  rw [Matrix.charpoly, hc]
  let M : Matrix (Fin 4) (Fin 4) ℤ[X] :=
    !![X-33,24,40,0; -20,X+15,24,0; -12,8,X+15,0;0,0,0,X-1]
  change M.det = _
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) = (!![X+15,24,0;8,X+15,0;0,0,X-1] : Matrix (Fin 3) (Fin 3) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (Fin.succAbove 1) = (!![-20,24,0;-12,X+15,0;0,0,X-1] : Matrix (Fin 3) (Fin 3) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 2) = (!![-20,X+15,0;-12,8,0;0,0,X-1] : Matrix (Fin 3) (Fin 3) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [h0, h1, h2, Matrix.det_fin_three, M, Fin.succAbove, Fin.castSucc, Fin.castAdd]
  ring

theorem W4_det : W4_C.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, W4_charpoly, Polynomial.coeff_zero_eq_eval_zero]
  norm_num

def W4_family (n : ℤ) : Mat4Z :=
  !![1+32*n+32*n*(n-1), -24*n-32*n*(n-1), -40*n-32*n*(n-1),0;
     20*n+16*n*(n-1), 1-16*n-16*n*(n-1), -24*n-16*n*(n-1),0;
     12*n+16*n*(n-1), -8*n-16*n*(n-1), 1-16*n-16*n*(n-1),0;
     0,0,0,1]

theorem W4_family_zero : W4_family 0 = 1 := by decide
theorem W4_family_one : W4_family 1 = W4_C := by decide

theorem W4_family_trace (n : ℤ) : (W4_family n).trace = 4 := by
  simp [Matrix.trace, Fin.sum_univ_succ, W4_family]
  ring

theorem W4_family_read (n : ℤ) :
    W4_family n 0 0 + W4_family n 0 1 = 1+8*n := by
  simp [W4_family]
  ring

theorem W4_family_injective : Function.Injective W4_family := by
  intro a b h
  have hh := congrArg (fun M : Mat4Z => M 0 0 + M 0 1) h
  change W4_family a 0 0 + W4_family a 0 1 =
    W4_family b 0 0 + W4_family b 0 1 at hh
  rw [W4_family_read, W4_family_read] at hh
  omega

theorem W4_family_add (a b : ℤ) :
    W4_family (a+b) = W4_family a * W4_family b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W4_family, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem W4_family_power (n : ℕ) : W4_family (n : ℤ) = W4_C^n := by
  induction n with
  | zero => simpa using W4_family_zero
  | succ n ih =>
    rw [Nat.cast_succ, W4_family_add, ih, W4_family_one, pow_succ]

theorem W4_power_trace (n : ℕ) : (W4_C^n).trace = 4 := by
  rw [← W4_family_power]
  exact W4_family_trace _

theorem W4_power_injective : Function.Injective (fun n : ℕ => W4_C^n) := by
  intro a b h
  change W4_C^a = W4_C^b at h
  rw [← W4_family_power, ← W4_family_power] at h
  have hh := W4_family_injective h
  omega

end W4Spectral

#print axioms W4_det
#print axioms W4_charpoly
#print axioms W4_family_add
#print axioms W4_power_injective


section W4Jordan
abbrev Mat4Q := Matrix (Fin 4) (Fin 4) ℚ

def W4_NQ : Mat4Q := !![32,-24,-40,0;20,-16,-24,0;12,-8,-16,0;0,0,0,0]
def W4_Jordan : Mat4Q := !![0,1,0,0;0,0,1,0;0,0,0,0;0,0,0,0]
def W4_basis : Mat4Q := !![64,32,1,0;32,20,0,0;32,12,0,0;0,0,0,1]
def W4_basisInv : Mat4Q :=
  !![0, -3/64, 5/64,0;0,1/8,-1/8,0;1,-1,-1,0;0,0,0,1]

theorem W4_rational_change : W4_N.map (fun x : ℤ => (x : ℚ)) = W4_NQ := by decide
theorem W4_basis_inverse : W4_basis*W4_basisInv=1 ∧ W4_basisInv*W4_basis=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [W4_basis, W4_basisInv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
theorem W4_jordan_intertwine : W4_NQ*W4_basis=W4_basis*W4_Jordan := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W4_NQ, W4_basis, W4_basisInv, W4_Jordan, Matrix.mul_apply, Fin.sum_univ_succ]
theorem W4_jordan_conjugacy : W4_basisInv*W4_NQ*W4_basis=W4_Jordan := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W4_NQ, W4_basis, W4_basisInv, W4_Jordan, Matrix.mul_apply, Fin.sum_univ_succ]
theorem W4_jordan_square :
    W4_Jordan*W4_Jordan = !![0,0,1,0;0,0,0,0;0,0,0,0;0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W4_NQ, W4_basis, W4_basisInv, W4_Jordan, Matrix.mul_apply, Fin.sum_univ_succ]
theorem W4_jordan_cube : W4_Jordan*W4_Jordan*W4_Jordan=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W4_NQ, W4_basis, W4_basisInv, W4_Jordan, Matrix.mul_apply, Fin.sum_univ_succ]

end W4Jordan

#print axioms W4_basis_inverse
#print axioms W4_jordan_conjugacy


section W5
abbrev Mat3Z := Matrix (Fin 3) (Fin 3) ℤ
def W5_X : Mat3Z := !![0,1,0;0,0,0;0,0,0]
def W5_Y : Mat3Z := !![0,0,0;0,0,1;0,0,0]
def W5_Z : Mat3Z := !![0,0,1;0,0,0;0,0,0]

theorem W5_xy : W5_X*W5_Y=W5_Z := by decide
theorem W5_yx : W5_Y*W5_X=0 := by decide
theorem W5_nonzero : W5_Z ≠ 0 := by decide
theorem W5_commutator : W5_X*W5_Y-W5_Y*W5_X=W5_Z := by decide
theorem W5_center_generators :
    W5_X*W5_Z=0 ∧ W5_Z*W5_X=0 ∧ W5_Y*W5_Z=0 ∧ W5_Z*W5_Y=0 := by decide
theorem W5_nilpotence : W5_X*W5_X=0 ∧ W5_Y*W5_Y=0 ∧ W5_Z*W5_Z=0 := by decide
theorem W5_trace_zero : W5_Z.trace=0 := by decide
theorem W5_group_commutator :
    (1+W5_X)*(1+W5_Y)*(1-W5_X)*(1-W5_Y)=1+W5_Z := by decide
theorem W5_group_inverse_x : (1+W5_X)*(1-W5_X)=1 ∧ (1-W5_X)*(1+W5_X)=1 := by decide
theorem W5_group_inverse_y : (1+W5_Y)*(1-W5_Y)=1 ∧ (1-W5_Y)*(1+W5_Y)=1 := by decide

end W5
#print axioms W5_commutator
#print axioms W5_center_generators
#print axioms W5_group_commutator


section W5General
variable {F : Type*} [Field F] [CharZero F]

theorem W5_scalar_CCR (n : ℕ) (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) F) (c : F)
    (h : A*B-B*A=c • (1 : Matrix (Fin n) (Fin n) F)) :
    c = 0 := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul,
    Matrix.trace_one] at ht
  have hnF : (n : F) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : c * (n : F) = 0 := by simpa [smul_eq_mul] using ht.symm
  exact (mul_eq_zero.mp hc).resolve_right hnF

def W5_coordinates (a b c d : F) : Matrix (Fin 3) (Fin 3) F :=
  !![a,b,d;0,a,c;0,0,a]

omit [CharZero F] in
theorem W5_coordinates_mul (a b c d p q r s : F) :
    W5_coordinates a b c d * W5_coordinates p q r s =
    W5_coordinates (a*p) (a*q+b*p) (a*r+c*p) (a*s+b*r+d*p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W5_coordinates, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

omit [CharZero F] in
theorem W5_coordinates_injective (a b c d p q r s : F)
    (h : W5_coordinates a b c d = W5_coordinates p q r s) :
    a=p ∧ b=q ∧ c=r ∧ d=s := by
  exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 2, congrFun (congrFun h 0) 2⟩

omit [CharZero F] in
theorem W5_central_all (a b c d : F) :
    W5_coordinates a b c d * W5_coordinates 0 0 0 1 =
    W5_coordinates 0 0 0 1 * W5_coordinates a b c d := by
  rw [W5_coordinates_mul, W5_coordinates_mul]
  simp

theorem W5_nonscalar (c : F) :
    W5_coordinates 0 0 0 1 ≠ c • (1 : Matrix (Fin 3) (Fin 3) F) := by
  intro h
  have hh := congrFun (congrFun h 0) 2
  simp [W5_coordinates, Matrix.one_apply] at hh

end W5General

#print axioms W5_scalar_CCR
#print axioms W5_coordinates_mul
#print axioms W5_central_all


section W5Determinant
variable {F : Type*} [Field F]

theorem W5_commutator_coordinates (a b c d p q r s : F) :
    W5_coordinates a b c d * W5_coordinates p q r s -
      W5_coordinates p q r s * W5_coordinates a b c d =
      W5_coordinates 0 0 0 (b*r-c*q) := by
  rw [W5_coordinates_mul, W5_coordinates_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W5_coordinates] <;> ring

theorem W5_double_commutator (a b c d p q r s u v w z : F) :
    let K := W5_coordinates a b c d * W5_coordinates p q r s -
      W5_coordinates p q r s * W5_coordinates a b c d
    K * W5_coordinates u v w z - W5_coordinates u v w z * K = 0 := by
  dsimp only
  rw [W5_commutator_coordinates, W5_commutator_coordinates]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W5_coordinates]

end W5Determinant

#print axioms W5_commutator_coordinates
#print axioms W5_double_commutator


section W6
abbrev Mat6Q := Matrix (Fin 6) (Fin 6) ℚ
def W6_B : Matrix (Fin 6) (Fin 5) ℚ :=
  !![-1,0,0,0,0;1,-1,0,0,0;0,1,-1,0,0;0,0,1,-1,0;0,0,0,1,-1;0,0,0,0,1]
def W6_WA : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![1,1/10,1,1,1]
def W6_WB : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![1,1,1/10,1,1]
def W6_LA : Mat6Q := W6_B*W6_WA*W6_B.transpose
def W6_LB : Mat6Q := W6_B*W6_WB*W6_B.transpose

theorem W6_residual :
    W6_LA-W6_LB=W6_B*(W6_WA-W6_WB)*W6_B.transpose := by
  simp only [W6_LA,W6_LB,Matrix.mul_sub,Matrix.sub_mul]

theorem W6_LA_explicit : W6_LA =
    !![1,-1,0,0,0,0;-1,11/10,-1/10,0,0,0;0,-1/10,11/10,-1,0,0;
       0,0,-1,2,-1,0;0,0,0,-1,2,-1;0,0,0,0,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W6_LA,W6_B,W6_WA,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Matrix.vecMul, dotProduct,Fin.sum_univ_succ]

theorem W6_LB_explicit : W6_LB =
    !![1,-1,0,0,0,0;-1,2,-1,0,0,0;0,-1,11/10,-1/10,0,0;
       0,0,-1/10,11/10,-1,0;0,0,0,-1,2,-1;0,0,0,0,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W6_LB,W6_B,W6_WB,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Matrix.vecMul, dotProduct,Fin.sum_univ_succ]

theorem W6_distinct : W6_LA ≠ W6_LB := by
  intro h
  have hh := congrFun (congrFun h 1) 1
  rw [W6_LA_explicit,W6_LB_explicit] at hh
  norm_num at hh

theorem W6_trace_A : W6_LA.trace=41/5 := by
  rw [W6_LA_explicit]
  norm_num [Matrix.trace,Fin.sum_univ_succ]

theorem W6_trace_B : W6_LB.trace=41/5 := by
  rw [W6_LB_explicit]
  norm_num [Matrix.trace,Fin.sum_univ_succ]

theorem W6_no_incidence_reconstruction :
    ¬ ∃ decode : Matrix (Fin 6) (Fin 5) ℚ → Mat6Q,
      decode W6_B=W6_LA ∧ decode W6_B=W6_LB := by
  rintro ⟨d,ha,hb⟩
  exact W6_distinct (ha.symm.trans hb)

end W6
#print axioms W6_residual
#print axioms W6_distinct
#print axioms W6_no_incidence_reconstruction


section W6Energy

def W6_weightsA : Fin 5 → ℚ := ![1,1/10,1,1,1]
def W6_weightsB : Fin 5 → ℚ := ![1,1,1/10,1,1]

def W6_pathL (w : Fin 5 → ℚ) : Mat6Q :=
  W6_B * Matrix.diagonal w * W6_B.transpose

theorem W6_energy (w : Fin 5 → ℚ) (x : Fin 6 → ℚ) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * W6_pathL w i j * x j) =
    ∑ k : Fin 5, w k * (x k.succ - x k.castSucc)^2 := by
  simp [W6_pathL, W6_B, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem W6_unique_weak_A (j : Fin 5) (hj : j ≠ 1) :
    W6_weightsA 1 < W6_weightsA j := by
  fin_cases j <;> norm_num [W6_weightsA] at *

theorem W6_unique_weak_B (j : Fin 5) (hj : j ≠ 2) :
    W6_weightsB 2 < W6_weightsB j := by
  have h : W6_weightsB 2 = 1/10 := by rfl
  rw [h]
  fin_cases j <;> norm_num [W6_weightsB] at *
  exact hj (by decide)

theorem W6_second_A : (W6_LA^2).trace = 511/25 := by
  rw [W6_LA_explicit]
  norm_num [pow_succ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem W6_second_B : (W6_LB^2).trace = 511/25 := by
  rw [W6_LB_explicit]
  norm_num [pow_succ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem W6_fourth_difference :
    (W6_LA^4).trace - (W6_LB^4).trace = (18/5) := by
  rw [W6_LA_explicit, W6_LB_explicit]
  norm_num [pow_succ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

end W6Energy

#print axioms W6_energy
#print axioms W6_unique_weak_A
#print axioms W6_fourth_difference


section W7

def W7_D (m : ℕ) (f : ZMod m → ℚ) (j : ZMod m) : ℚ :=
  (f (j+1)-f (j-1))/2

theorem W7_leibniz_residual (m : ℕ) (f g : ZMod m → ℚ) (j : ZMod m) :
    W7_D m (fun k => f k*g k) j - f j*W7_D m g j - g j*W7_D m f j =
    ((f (j+1)-f j)*(g (j+1)-g j) -
      (f (j-1)-f j)*(g (j-1)-g j))/2 := by
  unfold W7_D
  ring

theorem W7_local_cubic_identity (a b : ℚ) :
    a*b*(a-b) = ((b-a)^3 + a^3-b^3)/3 := by ring

theorem W7_local_split_identity (a b : ℚ) :
    a*b^2-a^2*b = -((b-a)^3+a^3-b^3)/3 := by ring

end W7

#print axioms W7_leibniz_residual
#print axioms W7_local_cubic_identity


section W7Global
open scoped BigOperators

theorem W7_sum_shift (m : ℕ) [NeZero m] (f : ZMod m → ℚ) :
    (∑ j, f (j+1)) = ∑ j, f j := by
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) f

theorem W7_sum_back (m : ℕ) [NeZero m] (f : ZMod m → ℚ) :
    (∑ j, f (j-1)) = ∑ j, f j := by
  simpa only [sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-1 : ZMod m)) f)

def W7_S (m : ℕ) [NeZero m] (u : ZMod m → ℚ) : ℚ :=
  ∑ j, (u (j+1)-u j)^3

def W7_A (m : ℕ) [NeZero m] (u : ZMod m → ℚ) : ℚ :=
  ∑ j, u j ^ 2 * W7_D m u j

def W7_conservative (m : ℕ) [NeZero m] (u : ZMod m → ℚ) : ℚ :=
  (∑ j, u j * W7_D m (fun k => u k ^ 2) j)/2

theorem W7_advection_identity (m : ℕ) [NeZero m] (u : ZMod m → ℚ) :
    W7_A m u = W7_S m u / 6 := by
  have hb := W7_sum_shift m (fun j => u j ^ 2 * u (j-1))
  simp only [add_sub_cancel_right] at hb
  have hc := W7_sum_shift m (fun j => u j ^ 3)
  unfold W7_A W7_S W7_D
  have h : (∑ j : ZMod m, (u (j+1)-u j)^3) =
      ∑ j : ZMod m, (u (j+1)^3-u j^3+3*(u j^2*u (j+1)-u (j+1)^2*u j)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hc, sub_self, zero_add]
  have ha : (∑ j : ZMod m, u j ^ 2 * ((u (j+1)-u (j-1))/2)) =
      (∑ j : ZMod m, (u j^2*u (j+1) - u j^2*u (j-1)))/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ha, Finset.sum_sub_distrib, ← hb]
  ring

theorem W7_conservative_identity (m : ℕ) [NeZero m] (u : ZMod m → ℚ) :
    W7_conservative m u = - W7_A m u / 2 := by
  have hb := W7_sum_shift m (fun j => u j * u (j-1)^2)
  have hc := W7_sum_shift m (fun j => u j^2 * u (j-1))
  simp only [add_sub_cancel_right] at hb hc
  unfold W7_conservative W7_A W7_D
  have h1 : (∑ j : ZMod m, u j * ((u (j+1)^2-u (j-1)^2)/2)) =
      ((∑ j : ZMod m, u j*u (j+1)^2)-(∑ j : ZMod m, u j*u (j-1)^2))/2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ j : ZMod m, u j^2 * ((u (j+1)-u (j-1))/2)) =
      ((∑ j : ZMod m, u j^2*u (j+1))-(∑ j : ZMod m, u j^2*u (j-1)))/2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1,h2, ← hb, ← hc]
  simp only [mul_comm (u _ ^ 2) (u _)]
  ring

def W7_drift (m : ℕ) [NeZero m] (alpha : ℚ) (u : ZMod m → ℚ) : ℚ :=
  -(1-alpha)*W7_A m u-alpha*W7_conservative m u

theorem W7_drift_identity (m : ℕ) [NeZero m] (alpha : ℚ) (u : ZMod m → ℚ) :
    W7_drift m alpha u = (3*alpha-2)*W7_S m u/12 := by
  rw [W7_drift, W7_conservative_identity, W7_advection_identity]
  ring

theorem W7_neutral (m : ℕ) [NeZero m] (u : ZMod m → ℚ) :
    W7_drift m (2/3) u = 0 := by
  rw [W7_drift_identity]
  ring

def W7_test (j : ZMod 3) : ℚ := if j=0 then 0 else if j=1 then 1 else 2

theorem W7_test_S : W7_S 3 W7_test = -6 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  unfold W7_S
  rw [h]
  have h01 : (0 : ZMod 3)+1 = 1 := by decide
  have h12 : (1 : ZMod 3)+1 = 2 := by decide
  have h20 : (2 : ZMod 3)+1 = 0 := by decide
  have hn01 : (0 : ZMod 3) ≠ 1 := by decide
  have hn02 : (0 : ZMod 3) ≠ 2 := by decide
  have hn12 : (1 : ZMod 3) ≠ 2 := by decide
  rw [Finset.sum_insert (by simp [hn01,hn02]), Finset.sum_insert (by simp [hn12]), Finset.sum_singleton]
  rw [h01,h12,h20]
  norm_num [W7_test, hn01, hn02, hn12, Ne.symm hn01, Ne.symm hn02, Ne.symm hn12]

theorem W7_neutral_unique (alpha : ℚ)
    (h : ∀ u : ZMod 3 → ℚ, W7_drift 3 alpha u = 0) : alpha = 2/3 := by
  have hh := h W7_test
  rw [W7_drift_identity, W7_test_S] at hh
  linarith

end W7Global

#print axioms W7_advection_identity
#print axioms W7_drift_identity
#print axioms W7_neutral_unique


section W8

-- Exact integer model of the local binary64 grid in the binade [2^53,2^54).
-- Adjacent representable integers differ by 2, ties choose the multiple of 4.
def W8_roundLocal (z : ℤ) : ℤ :=
  if z % 2 = 0 then z else if z % 4 = 1 then z-1 else z+1

def W8_round (z : ℤ) : ℤ :=
  if 2^53 ≤ |z| ∧ |z| < 2^54 then W8_roundLocal z else z

def W8_add (a b : ℤ) : ℤ := W8_round (a+b)

theorem W8_binade : (2:ℤ)^53 < 10^16 ∧ (10:ℤ)^16 < 2^54 := by decide
theorem W8_even_exact (z : ℤ) (h : z % 2 = 0) : W8_roundLocal z = z := by
  simp [W8_roundLocal,h]
theorem W8_tie_lower (z : ℤ) (h : z % 4 = 1) : W8_roundLocal z = z-1 := by
  have hn : z % 2 ≠ 0 := by omega
  simp [W8_roundLocal,hn,h]
theorem W8_tie_upper (z : ℤ) (h : z % 4 = 3) : W8_roundLocal z = z+1 := by
  have hn : z % 2 ≠ 0 := by omega
  have hm : z % 4 ≠ 1 := by omega
  simp [W8_roundLocal,hn,hm]
theorem W8_midpoint_rounding : W8_round (-(10:ℤ)^16+1) = -(10:ℤ)^16 := by decide
theorem W8_left : W8_add (W8_add (10^16) (-10^16)) 1 = 1 := by decide
theorem W8_right : W8_add (10^16) (W8_add (-10^16) 1) = 0 := by decide
theorem W8_associator :
    W8_add (W8_add (10^16) (-10^16)) 1 -
    W8_add (10^16) (W8_add (-10^16) 1) = 1 := by
  rw [W8_left, W8_right]
  norm_num
theorem W8_nonassociative :
    ¬ ∀ a b c : ℤ, W8_add (W8_add a b) c = W8_add a (W8_add b c) := by
  intro h
  have hh := h (10^16) (-10^16) 1
  rw [W8_left,W8_right] at hh
  omega

end W8
#print axioms W8_associator
#print axioms W8_nonassociative


section W9

def W9_stateEnergy (x : Fin 6 → Bool) : ℤ :=
  gramEnergy (fun j => if x j then 1 else 0)

def W9_levels : Finset ℤ :=
  Finset.univ.image W9_stateEnergy

theorem W9_state_count : Fintype.card (Fin 6 → Bool) = 64 := by
  simp [Fintype.card_fun]

set_option maxRecDepth 10000 in
theorem W9_exact_levels : W9_levels =
    {0,4896,14304,14752,15840,18432,29568,30208,
     32800,34336,53216,53664,54752,57344,82720,116736} := by decide

theorem W9_level_count : W9_levels.card = 16 := by
  rw [W9_exact_levels]
  decide

theorem W9_energy_bounds : ∀ x : Fin 6 → Bool,
    0 ≤ W9_stateEnergy x ∧ W9_stateEnergy x ≤ 116736 := by decide

theorem W9_max_attained : W9_stateEnergy (fun _ => true) = 116736 := by
  exact W3_gram_total

theorem W9_max_unique : ∀ x : Fin 6 → Bool,
    W9_stateEnergy x = 116736 ↔ x = (fun _ => true) := by decide

def W9_multiplicity (e : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : Fin 6 → Bool => W9_stateEnergy x = e)).card

theorem W9_histogram :
    ([0,4896,14304,14752,15840,18432,29568,30208,
      32800,34336,53216,53664,54752,57344,82720,116736] : List ℤ).map W9_multiplicity =
    [1,6,3,6,3,3,2,6,6,6,3,6,3,3,6,1] := by decide

end W9

#print axioms W9_exact_levels
#print axioms W9_energy_bounds
#print axioms W9_histogram


/-!
## Genealogical verification policy

The named witness is a certificate of a structural claim, not a count of
independent discoveries. Reuse an existing proved relation before introducing
a new one. Local consequences can be proved with have or example, while
stable named interfaces remain available for subsequent witnesses.
See PROOF-GENEALOGY.md for the reporting categories and dependency map.
-/

section W6Kernel

theorem W6_energy_zero_iff (w : Fin 5 → ℚ) (hw : ∀ k, 0 < w k)
    (x : Fin 6 → ℚ) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * W6_pathL w i j * x j) = 0 ↔
      ∀ i, x i = x 0 := by
  rw [W6_energy]
  constructor
  · intro h
    have hz : ∀ k : Fin 5, w k * (x k.succ - x k.castSucc)^2 = 0 := by
      intro k
      have hle : w k * (x k.succ - x k.castSucc)^2 ≤
          ∑ l : Fin 5, w l * (x l.succ - x l.castSucc)^2 :=
        Finset.single_le_sum (fun l _ => mul_nonneg (le_of_lt (hw l)) (sq_nonneg _))
          (Finset.mem_univ k)
      rw [h] at hle
      exact le_antisymm hle (mul_nonneg (le_of_lt (hw k)) (sq_nonneg _))
    have he : ∀ k : Fin 5, x k.succ = x k.castSucc := by
      intro k
      have hs := (mul_eq_zero.mp (hz k)).resolve_left (ne_of_gt (hw k))
      exact sub_eq_zero.mp (pow_eq_zero hs)
    have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    have h3 := he 3
    have h4 := he 4
    change x 1 = x 0 at h0
    change x 2 = x 1 at h1
    change x 3 = x 2 at h2
    change x 4 = x 3 at h3
    change x 5 = x 4 at h4
    intro i
    fin_cases i <;> simp_all
  · intro h
    apply Finset.sum_eq_zero
    intro k _
    rw [h k.succ, h k.castSucc, sub_self]
    simp

theorem W6_kernel_constant (w : Fin 5 → ℚ) (hw : ∀ k, 0 < w k)
    (x : Fin 6 → ℚ) (hx : Matrix.mulVec (W6_pathL w) x = 0) :
    ∀ i, x i = x 0 := by
  apply (W6_energy_zero_iff w hw x).mp
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrFun hx i
  change (∑ j : Fin 6, W6_pathL w i j * x j) = 0 at hi
  calc
    (∑ j : Fin 6, x i * W6_pathL w i j * x j) =
        x i * (∑ j : Fin 6, W6_pathL w i j * x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hi, mul_zero]

end W6Kernel
#print axioms W6_energy_zero_iff
#print axioms W6_kernel_constant


section W10
-- R: inner derivation in any associative ring.
def W10_ad {R : Type*} [Ring R] (n a : R) : R := n*a-a*n

theorem W10_inner_leibniz {R : Type*} [Ring R] (n a b : R) :
    W10_ad n (a*b) = W10_ad n a * b + a * W10_ad n b := by
  unfold W10_ad
  noncomm_ring

-- R: a derivation on a finite separated point algebra must vanish.
theorem W10_point_zero {m : ℕ} (d : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ))
    (h : ∀ a b, d (a*b) = d a*b + a*d b) : d = 0 := by
  classical
  have he (i : Fin m) : d (Pi.single i (1 : ℚ)) = 0 := by
    let e : Fin m → ℚ := Pi.single i 1
    have hh : e*e=e := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [e]
      · simp [e, Pi.single_eq_of_ne hj]
    have hd := h e e
    rw [hh] at hd
    change d e = 0
    funext j
    have hj := congrFun hd j
    change d e j = d e j * e j + e j * d e j at hj
    by_cases hij : j=i
    · subst j
      simp [e] at hj
      change d e i = 0
      linarith
    · simp [e, Pi.single_eq_of_ne hij] at hj
      exact hj
  apply LinearMap.ext
  intro a
  have ha : a = ∑ i : Fin m, a i • (Pi.single i (1 : ℚ) : Fin m → ℚ) := by
    funext k
    simp [Pi.single_apply, Finset.sum_apply]
  have hz : d a = 0 := by
    conv_lhs => rw [ha]
    simp [map_sum, he]
  simpa using hz

-- C: dual-number algebra in coordinates (a,b), epsilon squared is zero.
def W10_dualMul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1*b.1, a.1*b.2+a.2*b.1)

def W10_dualD (a : ℚ × ℚ) : ℚ × ℚ := (0,a.2)

theorem W10_dual_certificate :
    (∀ a b, W10_dualD (W10_dualMul a b) =
      W10_dualMul (W10_dualD a) b + W10_dualMul a (W10_dualD b)) ∧
    W10_dualMul (0,1) (0,1) = (0,0) ∧ W10_dualD (0,1) = (0,1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    apply Prod.ext <;> simp [W10_dualD,W10_dualMul,add_comm]
  · norm_num [W10_dualMul]
  · rfl

-- D: nilpotence of the W4 generator propagates to its inner derivation.
theorem W10_ad_fifth {R : Type*} [Ring R] (n : R) (hn : n*n*n=0) (a : R) :
    W10_ad n (W10_ad n (W10_ad n (W10_ad n (W10_ad n a)))) = 0 := by
  have hex : W10_ad n (W10_ad n (W10_ad n (W10_ad n (W10_ad n a)))) =
      (n*n*n)*(n*n*a) - 5 • ((n*n*n)*(n*a*n)) +
      10 • ((n*n*n)*(a*n*n)) - 10 • ((n*n*a)*(n*n*n)) +
      5 • ((n*a*n)*(n*n*n)) - (a*n*n)*(n*n*n) := by
    unfold W10_ad
    noncomm_ring
  rw [hex, hn]
  simp

-- C: no new Pell generator is introduced.
theorem W10_Pell_certificate :
    W10_ad W4_N W4_By ≠ 0 ∧
    ∀ a : Mat4Z, W10_ad W4_N (W10_ad W4_N (W10_ad W4_N
      (W10_ad W4_N (W10_ad W4_N a)))) = 0 := by
  constructor
  · decide
  · intro a
    exact W10_ad_fifth W4_N (by decide) a

end W10

-- M: optional bridge; W10_Pell_certificate above does not use this proof.
theorem Meta_W4_W10_nilpotence (a : Mat4Z) :
    W10_ad W4_N (W10_ad W4_N (W10_ad W4_N
      (W10_ad W4_N (W10_ad W4_N a)))) = 0 :=
  W10_ad_fifth W4_N W4_nilpotent_cube a

#print axioms Meta_W4_W10_nilpotence

#print axioms W10_inner_leibniz
#print axioms W10_point_zero
#print axioms W10_dual_certificate
#print axioms W10_Pell_certificate


section MetaBridges

-- M: exact identification of the two independently defined difference operators.
theorem Meta_W0_W7_operator (m : ℕ) (f : ZMod m → ℚ) (j : ZMod m) :
    centralCycle m f j = 2 * W7_D m f j := by
  unfold centralCycle W7_D
  ring

theorem Meta_W0_W7_kernel (m : ℕ) (f : ZMod m → ℚ) :
    (∀ j, W7_D m f j = 0) ↔ (∀ j, f (j+2)=f j) := by
  rw [← W0_kernel_iff m f]
  constructor
  · intro h j
    rw [Meta_W0_W7_operator, h j, mul_zero]
  · intro h j
    have hh := h j
    rw [Meta_W0_W7_operator] at hh
    linarith

-- M: two distinct histories attain the unique maximal binary endpoint energy.
theorem Meta_W3_W9_history_max :
    historyA ≠ historyB ∧
    gramHistory historyA = W9_stateEnergy (fun _ => true) ∧
    gramHistory historyB = W9_stateEnergy (fun _ => true) ∧
    (∀ x : Fin 6 → Bool, W9_stateEnergy x ≤ gramHistory historyA) := by
  refine ⟨W3_histories_distinct, ?_, ?_, ?_⟩
  · rw [W3_historyA_energy, W9_max_attained]
  · rw [W3_historyB_energy, W9_max_attained]
  · intro x
    rw [W3_historyA_energy]
    exact (W9_energy_bounds x).2

-- M: the nonzero W5 commutator is an instance of the general W10 derivation.
theorem Meta_W5_W10_inner :
    W10_ad W5_X W5_Y = W5_Z ∧
    W10_ad W5_X W5_Y ≠ 0 ∧
    (∀ a b : Mat3Z, W10_ad W5_X (a*b) =
      W10_ad W5_X a*b + a*W10_ad W5_X b) := by
  refine ⟨W5_commutator, ?_, W10_inner_leibniz W5_X⟩
  change W5_X*W5_Y-W5_Y*W5_X ≠ 0
  rw [W5_commutator]
  exact W5_nonzero

end MetaBridges
#print axioms Meta_W0_W7_kernel
#print axioms Meta_W3_W9_history_max
#print axioms Meta_W5_W10_inner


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

section MetaPellW11

def Meta_Pell_H (v : ℤ × ℤ) : ℤ × ℤ := (v.1,-v.2)

theorem Meta_Pell_reflection (x y : ℤ) :
    Meta_Pell_H (Meta_Pell_H (x,y)) = (x,y) ∧
    Q (Meta_Pell_H (x,y)) = Q (x,y) ∧
    Meta_Pell_H (3*x+4*(-y),2*x+3*(-y)) =
      (3*x-4*y,-2*x+3*y) := by
  refine ⟨?_,?_,?_⟩
  · simp [Meta_Pell_H]
  · unfold Meta_Pell_H Q
    dsimp
    ring
  · apply Prod.ext <;> simp [Meta_Pell_H] <;> ring

theorem Meta_K20_W11_phase (k : ZMod 6) :
    K20_reduce (-k) = W11_reflect (K20_reduce k) ∧
    K20_reduce (k+1) = W11_shift (K20_reduce k) ∧
    pOrbit 5 (-k).val = ((pOrbit 5 k.val).1,-(pOrbit 5 k.val).2) ∧
    areaMod 5 (pOrbit 5 (-k).val) = -areaMod 5 (pOrbit 5 k.val) := by
  revert k
  decide

theorem Meta_W0_W11_operator (f : ZMod 3 → ℤ) (j : ZMod 3) :
    centralCycle 3 f j = W11_diff f j := by rfl

end MetaPellW11
#print axioms W11_address_certificate
#print axioms W11_discrete_polarity
#print axioms Meta_Pell_reflection
#print axioms Meta_K20_W11_phase
#print axioms Meta_W0_W11_operator

end TASA
