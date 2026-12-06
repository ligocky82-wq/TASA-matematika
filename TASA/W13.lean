import Mathlib

namespace TASA

section W13
-- Independent forward differences; no earlier witness certificate is imported.
def W13_dx {A : Type*} [Add A] [OfNat A 1] {G : Type*} [AddGroup G]
    (f : A → A → G) (m n : A) : G := f (m+1) n-f m n
def W13_dy {A : Type*} [Add A] [OfNat A 1] {G : Type*} [AddGroup G]
    (f : A → A → G) (m n : A) : G := f m (n+1)-f m n

theorem W13_forward_product {A : Type*} [Add A] [OfNat A 1]
    {R : Type*} [CommRing R] (f g : A → A → R) (m n : A) :
    W13_dx (fun x y => f x y*g x y) m n =
      f m n*W13_dx g m n + g m n*W13_dx f m n +
      W13_dx f m n*W13_dx g m n := by
  unfold W13_dx
  ring

theorem W13_mixed_difference {A : Type*} [Add A] [OfNat A 1]
    {G : Type*} [AddCommGroup G] (f : A → A → G) (m n : A) :
    W13_dx (W13_dy f) m n=W13_dy (W13_dx f) m n := by
  simp only [W13_dx, W13_dy]
  abel

def W13_psi (m n : ZMod 4) : ℤ := if m=0 ∧ n=0 then 1 else 0
def W13_u1 := W13_dy W13_psi
def W13_u2 (m n : ZMod 4) : ℤ := -W13_dx W13_psi m n
def W13_div (m n : ZMod 4) : ℤ := W13_dx W13_u1 m n+W13_dy W13_u2 m n

def W13_C (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) : ℤ :=
  W13_dx (fun x y => f x y*W13_u1 x y) m n+
  W13_dy (fun x y => f x y*W13_u2 x y) m n
def W13_adv (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) : ℤ :=
  W13_u1 m n*W13_dx f m n+W13_u2 m n*W13_dy f m n

theorem W13a_certificate :
    (∀ m n, W13_div m n=0) ∧
    W13_C W13_u1 3 3-W13_adv W13_u1 3 3=1 ∧
    W13_C W13_u2 3 3-W13_adv W13_u2 3 3=1 ∧
    W13_C (fun _ _ => 0) 3 3-W13_adv (fun _ _ => 0) 3 3=0 := by decide

theorem W13a_flux_identity (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) :
    W13_C f m n-W13_adv f m n =
    f m n*W13_div m n+
      W13_dx f m n*W13_dx W13_u1 m n+
      W13_dy f m n*W13_dy W13_u2 m n := by
  unfold W13_C W13_adv W13_div W13_dx W13_dy
  ring

def W13_w1 (m _n : ℤ) : ℤ := m^2
def W13_w2 (m n : ℤ) : ℤ := -(2*m+1)*n
def W13_tau11 (m n : ℤ) := W13_w1 m n*W13_w1 m n
def W13_tau12 (m n : ℤ) := W13_w1 m n*W13_w2 m n
def W13_tau22 (m n : ℤ) := W13_w2 m n*W13_w2 m n
def W13_g1 (m n : ℤ) := W13_dx W13_tau11 m n+W13_dy W13_tau12 m n
def W13_g2 (m n : ℤ) := W13_dx W13_tau12 m n+W13_dy W13_tau22 m n
def W13_curl (m n : ℤ) := W13_dx W13_g2 m n-W13_dy W13_g1 m n

theorem W13b_div_free (m n : ℤ) :
    W13_dx W13_w1 m n+W13_dy W13_w2 m n=0 := by
  unfold W13_dx W13_dy W13_w1 W13_w2
  ring

theorem W13b_moments (a b : ℚ) :
    (a+(-a))/2=0 ∧ (a*b+(-a)*(-b))/2=a*b := by
  constructor <;> ring

theorem W13b_force (m n : ℤ) :
    W13_g1 m n=2*m^3+5*m^2+4*m+1 ∧
    W13_g2 m n=(2*m^2-1)*n+4*m^2+4*m+1 := by
  constructor <;> simp only [W13_g1,W13_g2,W13_dx,W13_dy,W13_tau11,W13_tau12,W13_tau22,W13_w1,W13_w2] <;> ring

theorem W13b_curl (m n : ℤ) :
    W13_curl m n=(4*m+2)*n+8*m+8 := by
  unfold W13_curl W13_dx W13_dy
  rw [(W13b_force (m+1) n).2,(W13b_force m n).2,
      (W13b_force m (n+1)).1,(W13b_force m n).1]
  ring

theorem W13b_certificate : W13_curl 0 0=8 := by
  rw [W13b_curl]
  norm_num

theorem W13b_no_pressure :
    ¬ ∃ q : ℤ → ℤ → ℤ,
      (∀ m n, W13_dx q m n=W13_g1 m n) ∧
      (∀ m n, W13_dy q m n=W13_g2 m n) := by
  rintro ⟨q,hx,hy⟩
  have hz : W13_curl 0 0=0 := by
    unfold W13_curl W13_dx W13_dy
    -- The four local derivative equalities replace the force values.
    have h1 := hy 1 0
    have h2 := hy 0 0
    have h3 := hx 0 1
    have h4 := hx 0 0
    simp only [W13_dx, W13_dy] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4 ⊢
    linarith
  rw [W13b_certificate] at hz
  norm_num at hz

theorem W13c_energy {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (m0 m u2 E : F) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hu : 0 ≤ u2) (hE : m*u2 ≤ 2*E) : u2 ≤ 2*E/m0 := by
  apply (le_div_iff₀ hm0).2
  calc
    u2*m0 = m0*u2 := mul_comm _ _
    _ ≤ m*u2 := mul_le_mul_of_nonneg_right hm hu
    _ ≤ 2*E := hE

theorem W13c_predecessor (S : ℤ) :
    S-1 < S ∧ ∀ s : ℤ, s<S → s≤S-1 := by
  constructor <;> omega


-- Compact support: the integer potential vanishes outside the 3 by 3 box.
def W13_phi (m n : ℤ) : ℤ :=
  if 0 ≤ m ∧ m ≤ 2 ∧ 0 ≤ n ∧ n ≤ 2 then m^2*n else 0
def W13_compact1 := W13_dy W13_phi
def W13_compact2 (m n : ℤ) : ℤ := -W13_dx W13_phi m n
def W13_compactVelocity (m n : ℤ) : ℤ × ℤ :=
  (W13_compact1 m n,W13_compact2 m n)

theorem W13_compact_div_free (m n : ℤ) :
    W13_dx W13_compact1 m n+W13_dy W13_compact2 m n=0 := by
  unfold W13_compact1 W13_compact2 W13_dx W13_dy
  ring

theorem W13_compact_outside (m n : ℤ)
    (h : m < 0 ∨ 2 < m ∨ n < 0 ∨ 2 < n) :
    W13_compactVelocity m n=(0,0) := by
  have hz : W13_phi m n=0 := by
    unfold W13_phi
    split
    · exfalso; omega
    · rfl
  have hx : W13_phi (m+1) n=0 := by
    unfold W13_phi
    split
    · have hm : m = -1 := by omega
      -- A boundary crossing at m=-1 enters m=0, where the potential is zero.
      rw [hm]
      norm_num
    · rfl
  have hy : W13_phi m (n+1)=0 := by
    unfold W13_phi
    split
    · have hn : n = -1 := by omega
      rw [hn]
      norm_num
    · rfl
  simp [W13_compactVelocity,W13_compact1,W13_compact2,W13_dx,W13_dy,hz,hx,hy]

def W13_compactNodes : List (ℤ × ℤ) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem W13_compact_values :
    W13_compactNodes.map (fun p => W13_compactVelocity p.1 p.2) =
    [(0,-1),(0,-2),(1,0),(1,-3),(-2,-6),(4,0),(4,4),(-8,8)] := by decide

def W13_packetEnergy (v : ℤ × ℤ) : ℤ := v.1^2+v.2^2

theorem W13_compact_energy :
    (W13_compactNodes.map (fun p => W13_packetEnergy (W13_compactVelocity p.1 p.2))).sum = 232 := by decide

def W13_compactTau11 (m n : ℤ) := (W13_compact1 m n)^2
def W13_compactTau12 (m n : ℤ) := W13_compact1 m n*W13_compact2 m n
def W13_compactTau22 (m n : ℤ) := (W13_compact2 m n)^2
def W13_compactG1 (m n : ℤ) :=
  W13_dx W13_compactTau11 m n+W13_dy W13_compactTau12 m n
def W13_compactG2 (m n : ℤ) :=
  W13_dx W13_compactTau12 m n+W13_dy W13_compactTau22 m n

theorem W13_compact_curl :
    W13_dx W13_compactG2 0 0-W13_dy W13_compactG1 0 0=8 := by decide

-- The two unit-mass packets have zero momentum and total kinetic energy |v|².
theorem W13_packet_pair (x y : ℚ) :
    x+(-x)=0 ∧ y+(-y)=0 ∧
    (x^2+y^2)/2+((-x)^2+(-y)^2)/2=x^2+y^2 := by
  constructor
  · ring
  constructor <;> ring

-- A pressure over any characteristic-zero field cannot absorb the integer force.
theorem W13b_no_pressure_field {F : Type*} [Field F] [CharZero F] :
    ¬ ∃ q : ℤ → ℤ → F,
      (∀ m n, W13_dx q m n=(W13_g1 m n : F)) ∧
      (∀ m n, W13_dy q m n=(W13_g2 m n : F)) := by
  rintro ⟨q,hx,hy⟩
  have he := W13_mixed_difference q (0 : ℤ) 0
  change W13_dy q (0+1) 0-W13_dy q 0 0 =
    W13_dx q 0 (0+1)-W13_dx q 0 0 at he
  rw [hy,hy,hx,hx] at he
  have h8 : ((W13_curl 0 0 : ℤ) : F)=0 := by
    unfold W13_curl W13_dx W13_dy
    push_cast
    exact sub_eq_zero.mpr he
  rw [W13b_certificate] at h8
  norm_num at h8

end W13
#print axioms W13a_certificate
#print axioms W13a_flux_identity
#print axioms W13b_curl
#print axioms W13b_no_pressure
#print axioms W13c_energy
#print axioms W13c_predecessor
#print axioms W13_compact_outside
#print axioms W13_compact_energy
#print axioms W13_compact_curl
#print axioms W13b_no_pressure_field
end TASA
