import Mathlib

namespace TASA

-- W16: independent finite increment and midpoint certificates.
def W16_Q (v : ℚ × ℚ) : ℚ := v.1^2-2*v.2^2
def W16_L (v h : ℚ × ℚ) : ℚ := 2*v.1*h.1-4*v.2*h.2
def W16_T (v : ℚ × ℚ) : ℚ × ℚ := (v.1+2*v.2,v.1+v.2)
def W16_P (v : ℚ × ℚ) : ℚ × ℚ := (3*v.1+4*v.2,2*v.1+3*v.2)
def W16_add (v h : ℚ × ℚ) : ℚ × ℚ := (v.1+h.1,v.2+h.2)
def W16_sub (v w : ℚ × ℚ) : ℚ × ℚ := (v.1-w.1,v.2-w.2)
def W16_mid (v w : ℚ × ℚ) : ℚ × ℚ := ((v.1+w.1)/2,(v.2+w.2)/2)

theorem W16_full_increment (v h : ℚ × ℚ) :
    W16_Q (W16_add v h)-W16_Q v=W16_L v h+W16_Q h := by
  unfold W16_Q W16_L W16_add
  ring

theorem W16_T_certificate (v : ℚ × ℚ) :
    W16_L v (W16_sub (W16_T v) v)=0 ∧
    W16_Q (W16_sub (W16_T v) v)= -2*W16_Q v ∧
    W16_Q (W16_T v)-W16_Q v= -2*W16_Q v := by
  simp only [W16_L,W16_Q,W16_sub,W16_T]
  constructor
  · ring
  constructor <;> ring

theorem W16_P_certificate (v : ℚ × ℚ) :
    W16_L v (W16_sub (W16_P v) v)=4*W16_Q v ∧
    W16_Q (W16_sub (W16_P v) v)= -4*W16_Q v ∧
    W16_Q (W16_P v)-W16_Q v=0 := by
  simp only [W16_L,W16_Q,W16_sub,W16_P]
  constructor
  · ring
  constructor <;> ring

theorem W16_midpoint_exact (v w : ℚ × ℚ) :
    W16_Q w-W16_Q v=W16_L (W16_mid v w) (W16_sub w v) := by
  unfold W16_Q W16_L W16_mid W16_sub
  ring

theorem W16_cubic_residual (x h : ℚ) :
    (x+h)^3-x^3-3*(x+h/2)^2*h=h^3/4 := by ring

theorem W16_no_common_midpoint :
    ¬ ∃ m : ℚ, (2:ℚ)^2=2*m*2 ∧ (2:ℚ)^3=3*m^2*2 := by
  rintro ⟨m,hq,hc⟩
  have hm : m=1 := by linarith
  norm_num [hm] at hc

theorem W16_no_multiplicative_intertwiner
    (V : ℚ → ℚ → ℚ) -- local scalar representatives of g and g²
    (hstep : ∀ x, V 1 (x+1)-V 1 x=1)
    (hsquare : ∀ x, V 2 x=(V 1 x)^2)
    (hderiv : ∀ x, V 2 (x+1)-V 2 x=2*V 1 x) : False := by
  have ha := hstep 0
  have hb := hderiv 0
  rw [hsquare,hsquare] at hb
  have he : V 1 (0+1)=V 1 0+1 := by linarith
  rw [he] at hb
  nlinarith

theorem W16_square_residual (g : ℚ) :
    (g+1)^2-g^2-2*g=1 := by ring

-- First jets of t² and zero coincide, but full evaluation at one separates them.
open Polynomial in
theorem W16_jet_collision :
    ((X^2 : ℚ[X]).eval 0= (0 : ℚ[X]).eval 0) ∧
    ((X^2 : ℚ[X]).derivative.eval 0=(0 : ℚ[X]).derivative.eval 0) ∧
    ((X^2 : ℚ[X]).eval 1 ≠ (0 : ℚ[X]).eval 1) := by
  norm_num [derivative_pow]

theorem W16_jet_norm (x y t : ℚ) :
    W16_Q (x+2*t*y,y+t*x)=W16_Q (x,y)-2*t^2*W16_Q (x,y) := by
  unfold W16_Q
  ring

theorem W16_midpoint_norm (v : ℚ × ℚ) :
    W16_Q (W16_mid v (W16_T v))=W16_Q v/2 := by
  unfold W16_Q W16_mid W16_T
  ring

theorem W16_midpoint_not_integer (x y : ℤ)
    (h : x^2-2*y^2=1 ∨ x^2-2*y^2= -1) :
    ¬ ∃ z : ℤ, 2*z=2*y+x := by
  rintro ⟨z,hz⟩
  have hx : x=2*(z-y) := by omega
  rcases h with h | h <;> rw [hx] at h
  · have he : 2*(2*(z-y)^2-y^2)=1 := by nlinarith
    omega
  · have he : 2*(2*(z-y)^2-y^2)= -1 := by nlinarith
    omega

def W16_ratio (v : ℚ × ℚ) := v.1/v.2
theorem W16_mediant_certificate :
    W16_Q (W16_mid (1,1) (3,2))= -1/2 ∧
    W16_ratio (W16_add (1,1) (3,2))=4/3 ∧
    (W16_ratio (1,1)+W16_ratio (3,2))/2=5/4 := by
  norm_num [W16_Q,W16_mid,W16_ratio,W16_add]

theorem W16_ratio_collision :
    W16_ratio (3,2)=W16_ratio (6,4) ∧
    W16_ratio (W16_add (1,1) (3,2)) ≠
    W16_ratio (W16_add (1,1) (6,4)) := by
  norm_num [W16_ratio,W16_add]

theorem W16_shift_product {A R : Type*} [CommRing R]
    (s : A → A) (f g : A → R) (a : A) :
    f (s a)*g (s a)-f a*g a =
    f a*(g (s a)-g a)+g a*(f (s a)-f a)+
      (f (s a)-f a)*(g (s a)-g a) := by ring

theorem W16_telescope (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1)-f j))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

#print axioms W16_full_increment
#print axioms W16_T_certificate
#print axioms W16_P_certificate
#print axioms W16_no_common_midpoint
#print axioms W16_no_multiplicative_intertwiner
#print axioms W16_jet_collision
#print axioms W16_midpoint_not_integer
#print axioms W16_ratio_collision
#print axioms W16_telescope
end TASA
