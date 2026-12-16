import TASA.GenezeII.Spectrum
import TASA.GenezeII.Polarization
import Mathlib

/-! G.20–G.21. Complex roots of the native binomial carrier, their exact
addresses and multiplicative phase transport. The root sets here are
those of classA/classB, not of the Riemann zeta function. -/
namespace TASA.GenezeII.Inheritance
open TASA.GenezeII
open TASA.GenezeII.Spectrum

noncomputable section

def radiusInv : ℂ := (Real.sqrt 2 : ℝ)

theorem radiusInv_square : radiusInv^2=2 := by
  unfold radiusInv
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem radiusInv_ne_zero : radiusInv ≠ 0 := by
  intro h
  have he := radiusInv_square
  rw [h] at he
  norm_num at he

def generator (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (4*k:ℕ))

theorem primitive_generator (k : ℕ) (hk : 0 < k) :
    IsPrimitiveRoot (generator k) (4*k) := by
  exact Complex.isPrimitiveRoot_exp (4*k) (by omega)

def root (k j : ℕ) : ℂ := generator k^j/radiusInv

theorem normalized_root (k j : ℕ) : radiusInv * root k j=generator k^j := by
  unfold root
  rw [mul_comm radiusInv,div_mul_cancel₀ _ radiusInv_ne_zero]

theorem normalized_w (z : ℂ) : w z=(radiusInv*z)^2 := by
  rw [mul_pow,radiusInv_square]
  rfl

theorem carrier_normalized (k : ℕ) (z : ℂ) :
    w z^(2*k)=(radiusInv*z)^(4*k) := by
  rw [normalized_w,← pow_mul]
  rw [show 2*(2*k)=4*k by omega]

theorem root_in_carrier (k j : ℕ) (hk : 0 < k) :
    classA k (root k j)=0 ∨ classB k (root k j)=0 := by
  apply (spectrum_union k _).mp
  rw [carrier_normalized,normalized_root,← pow_mul,mul_comm j (4*k),pow_mul,
    (primitive_generator k hk).pow_eq_one,one_pow]

theorem root_injective_in_layer (k i j : ℕ) (hk : 0 < k)
    (hi : i < 4*k) (hj : j < 4*k) (he : root k i=root k j) : i=j := by
  apply (primitive_generator k hk).pow_inj hi hj
  rw [← normalized_root k i,← normalized_root k j,he]

theorem root_complete (k : ℕ) (hk : 0 < k) (z : ℂ) :
    (classA k z=0 ∨ classB k z=0) ↔ ∃ j : ℕ, j < 4*k ∧ root k j=z := by
  constructor
  · intro h
    letI : NeZero (4*k) := ⟨by omega⟩
    have hz := (spectrum_union k z).mpr h
    rw [carrier_normalized] at hz
    obtain ⟨j,hj,he⟩ := (primitive_generator k hk).eq_pow_of_pow_eq_one hz
    refine ⟨j,hj,?_⟩
    unfold root
    apply (div_eq_iff radiusInv_ne_zero).2
    simpa only [mul_comm radiusInv z] using he
  · rintro ⟨j,_,rfl⟩
    exact root_in_carrier k j hk

theorem root_unique (k : ℕ) (hk : 0 < k) (z : ℂ)
    (h : classA k z=0 ∨ classB k z=0) :
    ∃! j : ℕ, j < 4*k ∧ root k j=z := by
  obtain ⟨j,hj,he⟩ := (root_complete k hk z).mp h
  refine ⟨j,⟨hj,he⟩,?_⟩
  intro i hi
  exact root_injective_in_layer k i j hk hi.1 hj (hi.2.trans he.symm)

def rootEquiv (k : ℕ) (hk : 0 < k) :
    Fin (4*k) ≃ {z : ℂ // classA k z=0 ∨ classB k z=0} :=
  Equiv.ofBijective (fun j => ⟨root k j,root_in_carrier k j hk⟩) (by
    constructor
    · intro i j h
      apply Fin.ext
      exact root_injective_in_layer k i j hk i.isLt j.isLt (congrArg Subtype.val h)
    · intro z
      obtain ⟨j,hj,he⟩ := (root_complete k hk z.1).mp z.2
      exact ⟨⟨j,hj⟩,Subtype.ext he⟩)

theorem root_count (k : ℕ) (hk : 0 < k) :
    Nat.card {z : ℂ // classA k z=0 ∨ classB k z=0}=4*k := by
  rw [← Nat.card_congr (rootEquiv k hk)]
  simp

theorem generator_half (k : ℕ) (hk : 0 < k) :
    generator k^(2*k)= -1 := by
  have h := (primitive_generator k hk).pow (a:=2*k) (b:=2)
    (by omega) (by omega)
  exact h.eq_neg_one_of_two_right

theorem root_signed_power (k j : ℕ) (hk : 0 < k) :
    w (root k j)^k=(-1:ℂ)^j := by
  rw [normalized_w,← pow_mul,normalized_root,← pow_mul,mul_comm j (2*k),
    pow_mul,generator_half k hk]

theorem root_even_A (k m : ℕ) (hk : 0 < k) :
    classA k (root k (2*m))=0 := by
  apply (classA_zero _ _).mpr
  rw [root_signed_power k _ hk,pow_mul]
  norm_num

theorem root_odd_B (k m : ℕ) (hk : 0 < k) :
    classB k (root k (2*m+1))=0 := by
  apply (classB_zero _ _).mpr
  rw [root_signed_power k _ hk,pow_succ,pow_mul]
  norm_num

theorem classA_iff_even (k j : ℕ) (hk : 0 < k) :
    classA k (root k j)=0 ↔ j%2=0 := by
  have h : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
  rcases h with he | ho
  · have ha : classA k (root k j)=0 := by
      calc
        _ = classA k (root k (2*(j/2))) := congrArg (fun t => classA k (root k t)) he
        _ = 0 := root_even_A k _ hk
    exact ⟨fun _ => by omega,fun _ => ha⟩
  · have hb : classB k (root k j)=0 := by
      calc
        _ = classB k (root k (2*(j/2)+1)) := congrArg (fun t => classB k (root k t)) ho
        _ = 0 := root_odd_B k _ hk
    constructor
    · intro ha
      exact (spectrum_disjoint k _ ⟨ha,hb⟩).elim
    · intro hn
      omega

theorem classB_iff_odd (k j : ℕ) (hk : 0 < k) :
    classB k (root k j)=0 ↔ j%2=1 := by
  constructor
  · intro hb
    by_contra hn
    have he : j%2=0 := by omega
    exact spectrum_disjoint k _ ⟨(classA_iff_even k j hk).mpr he,hb⟩
  · intro h
    rcases root_in_carrier k j hk with ha | hb
    · have he := (classA_iff_even k j hk).mp ha
      omega
    · exact hb

-- Compare both depths inside the same primitive carrier, without rounding.
theorem generator_common (k h j : ℕ) (hk : 0 < k) (hh : 0 < h) :
    generator k^j=generator (k*h)^(j*h) := by
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hhC : (h:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hh)
  unfold generator
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hkC,hhC]
  <;> ring

theorem root_address_iff (k j h l : ℕ) (hk : 0 < k) (hh : 0 < h)
    (hj : j < 4*k) (hl : l < 4*h) :
    root k j=root h l ↔ sameAddress k j h l := by
  have e1 := generator_common k h j hk hh
  have e2 := generator_common h k l hh hk
  rw [mul_comm h k] at e2
  have h1 : j*h < 4*(k*h) := by
    have ht := Nat.mul_lt_mul_of_pos_right hj hh
    nlinarith only [ht]
  have h2 : l*k < 4*(k*h) := by
    have ht := Nat.mul_lt_mul_of_pos_right hl hk
    nlinarith only [ht]
  constructor
  · intro he
    unfold sameAddress
    apply (primitive_generator (k*h) (Nat.mul_pos hk hh)).pow_inj h1 h2
    rw [← e1,← e2,← normalized_root k j,← normalized_root h l,he]
  · intro he
    unfold sameAddress at he
    unfold root
    rw [e1,e2,he]

theorem root_transport (k j m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hj : j < 4*k) : root k j=root (m*k) (m*j) := by
  apply (root_address_iff k j (m*k) (m*j) hk (Nat.mul_pos hm hk) _ _).mpr
  · exact sameAddress_scale k j m
  · exact hj
  · exact address_scale_in_range k j m hj hm

-- G.21: the phase index is transported, not merely its sign.
def phaseIndex (j : ℕ) : ℕ := j%4

theorem phase_transport (m j : ℕ) :
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 := by
  exact Nat.mul_mod m j 4

theorem phase_table (m j : ℕ) :
    (m%4=0 → phaseIndex (m*j)=0) ∧
    (m%4=1 → phaseIndex (m*j)=phaseIndex j) ∧
    (m%4=2 → phaseIndex (m*j)=(2*phaseIndex j)%4) ∧
    (m%4=3 → phaseIndex (m*j)=(3*phaseIndex j)%4) := by
  unfold phaseIndex
  rw [Nat.mul_mod m j 4]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [h]

theorem polarity_transport (m j : ℕ) :
    Polarization.norm (m*j)=(Polarization.norm j)^m := by
  rw [Polarization.norm,Phase.norm_coordinates,Polarization.norm,Phase.norm_coordinates,
    mul_comm m j,pow_mul]

theorem A_absorbs (m j : ℕ) (hj : j%2=0) : (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hj,mul_zero,Nat.zero_mod]

theorem B_to_A_even (m j : ℕ) (hm : m%2=0) :
    (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hm,zero_mul,Nat.zero_mod]

theorem B_stays_B_odd (m j : ℕ) (hm : m%2=1) (hj : j%2=1) :
    (m*j)%2=1 := by
  rw [Nat.mul_mod m j 2,hm,hj]
  decide

theorem A0_absorbs (m j : ℕ) (hj : phaseIndex j=0) :
    phaseIndex (m*j)=0 := by
  rw [phase_transport,hj,mul_zero,Nat.zero_mod]

theorem B_transport_equiv (k j m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hj : j%2=1) :
    classA (m*k) (root (m*k) (m*j))=0 ↔ m%2=0 := by
  rw [classA_iff_even _ _ (Nat.mul_pos hm hk),Nat.mul_mod m j 2,hj,mul_one]
  simp

end
end TASA.GenezeII.Inheritance

#print axioms TASA.GenezeII.Inheritance.radiusInv_square
#print axioms TASA.GenezeII.Inheritance.radiusInv_ne_zero
#print axioms TASA.GenezeII.Inheritance.primitive_generator
#print axioms TASA.GenezeII.Inheritance.normalized_root
#print axioms TASA.GenezeII.Inheritance.normalized_w
#print axioms TASA.GenezeII.Inheritance.carrier_normalized
#print axioms TASA.GenezeII.Inheritance.root_in_carrier
#print axioms TASA.GenezeII.Inheritance.root_injective_in_layer
#print axioms TASA.GenezeII.Inheritance.root_complete
#print axioms TASA.GenezeII.Inheritance.root_unique
#print axioms TASA.GenezeII.Inheritance.root_count
#print axioms TASA.GenezeII.Inheritance.generator_half
#print axioms TASA.GenezeII.Inheritance.root_signed_power
#print axioms TASA.GenezeII.Inheritance.root_even_A
#print axioms TASA.GenezeII.Inheritance.root_odd_B
#print axioms TASA.GenezeII.Inheritance.classA_iff_even
#print axioms TASA.GenezeII.Inheritance.classB_iff_odd
#print axioms TASA.GenezeII.Inheritance.generator_common
#print axioms TASA.GenezeII.Inheritance.root_address_iff
#print axioms TASA.GenezeII.Inheritance.root_transport
#print axioms TASA.GenezeII.Inheritance.phase_transport
#print axioms TASA.GenezeII.Inheritance.phase_table
#print axioms TASA.GenezeII.Inheritance.polarity_transport
#print axioms TASA.GenezeII.Inheritance.A_absorbs
#print axioms TASA.GenezeII.Inheritance.B_to_A_even
#print axioms TASA.GenezeII.Inheritance.B_stays_B_odd
#print axioms TASA.GenezeII.Inheritance.A0_absorbs
#print axioms TASA.GenezeII.Inheritance.B_transport_equiv
