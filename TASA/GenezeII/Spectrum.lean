import TASA.GenezeII.Phase
import TASA.AppendixYBridgeX
import Mathlib

open scoped BigOperators

/-! G.12 continuation and G.13–G.16: rotation residual, complementary
binomial spectrum, exact rational birth addresses, and the original
Pell return modulus. The complex root parametrization is a separate
obligation; the address algebra below uses exact natural numbers. -/
namespace TASA.GenezeII.Spectrum
open TASA.GenezeII
open TASA.AppendixY

-- G.12: a rational rotation and its exact residual energy.
def rotate (u v : ℚ) (x : Phase.Quad ℚ) : Phase.Quad ℚ :=
  (u*x.1-v*x.2.1,v*x.1+u*x.2.1,
   u*x.2.2.1-v*x.2.2.2,v*x.2.2.1+u*x.2.2.2)

def subQuad (x y : Phase.Quad ℚ) : Phase.Quad ℚ :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rotation_energy (u v : ℚ) (x : Phase.Quad ℚ) :
    Phase.energy (rotate u v x)=(u^2+v^2)*Phase.energy x := by
  simp only [rotate,Phase.energy]
  ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rotation_residual (u v : ℚ) (x : Phase.Quad ℚ)
    (h : u^2+v^2=1) :
    Phase.energy (subQuad x (rotate u v (rotate u v x))) =
      4*v^2*Phase.energy x := by
  calc
    _ = (4*v^2+(u^2+v^2-1)^2)*Phase.energy x := by
      simp only [subQuad,rotate,Phase.energy]
      ring
    _ = _ := by rw [h]; ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rational_rotation_unit (a b : ℚ) (h : a^2+b^2≠0) :
    ((a^2-b^2)/(a^2+b^2))^2+((2*a*b)/(a^2+b^2))^2=1 := by
  field_simp [h]
  ring

-- G.13: exact binomial identities, over any commutative ring.
def w {R : Type*} [CommRing R] (z : R) : R := 2*z^2
def classA {R : Type*} [CommRing R] (k : ℕ) (z : R) : R := 1-w z^k
def classB {R : Type*} [CommRing R] (k : ℕ) (z : R) : R := 1+w z^k

theorem w_power {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    w z^k=(2:R)^k*z^(2*k) := by
  unfold w
  rw [mul_pow,pow_mul]

theorem classA_form {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z=1-(2:R)^k*z^(2*k) := by
  rw [classA,w_power]

theorem classB_form {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classB k z=1+(2:R)^k*z^(2*k) := by
  rw [classB,w_power]

theorem class_sum {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z+classB k z=2 := by
  unfold classA classB
  ring

theorem class_product {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z*classB k z=1-w z^(2*k) := by
  unfold classA classB
  rw [pow_mul]
  ring

theorem classA_zero {F : Type*} [Field F] (k : ℕ) (z : F) :
    classA k z=0 ↔ w z^k=1 := by
  unfold classA
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    rw [h,sub_self]

theorem classB_zero {F : Type*} [Field F] (k : ℕ) (z : F) :
    classB k z=0 ↔ w z^k= -1 := by
  unfold classB
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h,add_neg_cancel]

theorem spectrum_union {F : Type*} [Field F] (k : ℕ) (z : F) :
    w z^(2*k)=1 ↔ classA k z=0 ∨ classB k z=0 := by
  rw [← mul_eq_zero, class_product]
  constructor
  · intro h
    rw [h,sub_self]
  · intro h
    exact (sub_eq_zero.mp h).symm

theorem spectrum_disjoint {F : Type*} [Field F] [CharZero F]
    (k : ℕ) (z : F) : ¬ (classA k z=0 ∧ classB k z=0) := by
  intro h
  have hs := class_sum k z
  rw [h.1,h.2,add_zero] at hs
  exact (by norm_num : (0:F)≠2) hs

-- G.14: inherited zeros follow exact powers; signs cannot be guessed
-- from numerical proximity. These laws include both branch types.
theorem descendant_power {R : Type*} [CommRing R]
    (z : R) (k m : ℕ) (e : R) (h : w z^k=e) :
    w z^(k*m)=e^m := by rw [pow_mul,h]

theorem A_inherited {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classA k z=0) : classA (k*m) z=0 := by
  apply (classA_zero _ _).mpr
  rw [descendant_power z k m 1 ((classA_zero _ _).mp h),one_pow]

theorem B_inherited_even {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classB k z=0) : classA (k*(2*m)) z=0 := by
  apply (classA_zero _ _).mpr
  rw [descendant_power z k (2*m) (-1) ((classB_zero _ _).mp h),pow_mul]
  norm_num

theorem B_inherited_odd {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classB k z=0) : classB (k*(2*m+1)) z=0 := by
  apply (classB_zero _ _).mpr
  rw [descendant_power z k (2*m+1) (-1) ((classB_zero _ _).mp h),pow_succ,pow_mul]
  norm_num

theorem common_power_constraint {R : Type*} [CommRing R]
    (z : R) (k h u v : ℕ) (e f : R)
    (hk : w z^k=e) (hh : w z^h=f) (he : k*u=h*v) :
    e^u=f^v := by
  rw [← hk,← hh,← pow_mul,← pow_mul,he]

-- G.15: exact phase-address equality j/(4k)=l/(4h), via cross products.
def sameAddress (k j h l : ℕ) : Prop := j*h=l*k

theorem sameAddress_scale (k j m : ℕ) :
    sameAddress k j (m*k) (m*j) := by
  unfold sameAddress
  ring

attribute [-instance] Int.instNormedCommRing in
theorem address_scale_in_range (k j m : ℕ) (hj : j < 4*k) (hm : 0 < m) :
    m*j < 4*(m*k) := by
  have h := Nat.mul_lt_mul_of_pos_left hj hm
  nlinarith only [h]

def fresh (k j : ℕ) : Prop :=
  ∀ h l : ℕ, 0<h → h<k → l<4*h → ¬ sameAddress k j h l

theorem coprime_minimum_depth (k j h l : ℕ) (hh : 0<h)
    (hc : Nat.Coprime k j) (he : sameAddress k j h l) : k≤h := by
  have hd : k ∣ j*h := ⟨l,by simpa [sameAddress,mul_comm] using he⟩
  exact Nat.le_of_dvd hh (hc.dvd_of_dvd_mul_left hd)

theorem coprime_fresh (k j : ℕ) (hc : Nat.Coprime k j) : fresh k j := by
  intro h l hh hlt _ he
  exact (not_le_of_gt hlt) (coprime_minimum_depth k j h l hh hc he)

attribute [-instance] Int.instNormedCommRing in
theorem common_divisor_earlier (k j g h l : ℕ)
    (hk : k=g*h) (hj : j=g*l) (hg : 1<g) (hh : 0<h)
    (hr : j<4*k) : ¬ fresh k j := by
  have hlt : h<k := by
    rw [hk]
    simpa using Nat.mul_lt_mul_of_pos_right hg hh
  have hl : l<4*h := by
    by_contra hn
    have hm := Nat.mul_le_mul_left g (show 4*h≤l by omega)
    rw [hk,hj] at hr
    nlinarith only [hr,hm]
  intro hf
  apply hf h l hh hlt hl
  unfold sameAddress
  rw [hk,hj]
  ring

theorem fresh_iff_coprime (k j : ℕ) (hk : 0<k) (hj : j<4*k) :
    fresh k j ↔ Nat.Coprime k j := by
  constructor
  · intro hf
    by_contra hn
    let g := Nat.gcd k j
    have hg0 : 0<g := Nat.gcd_pos_of_pos_left j hk
    have hg1 : g≠1 := hn
    have hg : 1<g := by omega
    obtain ⟨h,hh⟩ := Nat.gcd_dvd_left k j
    obtain ⟨l,hl⟩ := Nat.gcd_dvd_right k j
    change k=g*h at hh
    change j=g*l at hl
    have hh0 : 0<h := by
      by_contra hz
      have he : h=0 := by omega
      rw [he,mul_zero] at hh
      omega
    exact (common_divisor_earlier k j g h l hh hl hg hh0 hj) hf
  · exact coprime_fresh k j

-- Each address j has a unique quarter-sector r and remainder a.
attribute [-instance] Int.instNormedCommRing in
theorem sector_address_range (k r a : ℕ) (hr : r<4) (ha : a<k) :
    a+k*r<4*k := by
  have hb := Nat.mul_le_mul_left k (show r≤3 by omega)
  nlinarith only [ha,hb]

theorem sector_fresh (k r a : ℕ) (hk : 0<k) (hr : r<4) (ha : a<k) :
    fresh k (a+k*r) ↔ Nat.Coprime k a := by
  rw [fresh_iff_coprime _ _ hk (sector_address_range k r a hr ha)]
  exact Nat.coprime_add_mul_left_right k a r

theorem sector_decomposition (k j : ℕ) (hk : 0<k) (hj : j<4*k) :
    ∃ r a : ℕ, r<4 ∧ a<k ∧ j=a+k*r := by
  refine ⟨j/k,j%k,?_,Nat.mod_lt j hk,(Nat.mod_add_div j k).symm⟩
  apply (Nat.div_lt_iff_lt_mul hk).2
  simpa [mul_comm] using hj

theorem sector_unique (k r s a b : ℕ) (hk : 0<k)
    (ha : a<k) (hb : b<k) (he : a+k*r=b+k*s) :
    r=s ∧ a=b := by
  have hm := congrArg (fun x : ℕ => x%k) he
  simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  have hs : k*r=k*s := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hk hs,hm⟩

-- Capacity is read from the original Pell register (X.3), rather than
-- supplied by an independent arithmetic counting function.
attribute [-instance] Int.instNormedCommRing Int.instNormMulClass in
theorem native_bit_iff (k a : ℕ) (hk : 0 < k) :
    BridgeX.rootBit k a = 1 ↔ Nat.Coprime k a := by
  unfold BridgeX.rootBit
  have he := BridgeX.X3_coprime k a hk
  change Nat.gcd (BridgeX.rootN k) (BridgeX.rootN a)=2 ↔ Nat.Coprime k a at he
  by_cases h : Nat.gcd (BridgeX.rootN k) (BridgeX.rootN a)=2
  · rw [if_pos h]
    exact ⟨fun _ => he.mp h, fun _ => rfl⟩
  · have hn : ¬ Nat.Coprime k a := fun hh => h (he.mpr hh)
    simp [h,hn]

def nativeCapacity (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun a => BridgeX.rootBit k a=1)).card

theorem native_capacity_read (k : ℕ) :
    nativeCapacity k = ((Finset.range k).filter (fun a => Nat.Coprime k a)).card := by
  by_cases hk : 0 < k
  · unfold nativeCapacity
    congr 1
    ext a
    simp only [Finset.mem_filter,native_bit_iff k a hk]
  · have h : k=0 := by omega
    subst k
    simp [nativeCapacity]

-- The half-open address register and the positive-address Y register
-- count the same full period; the endpoints have identical occupancy.
theorem native_capacity_count (k : ℕ) :
    (nativeCapacity k : ℤ) = Y_count k k := by
  rw [native_capacity_read]
  let f : ℕ → ℤ := fun a => if Nat.Coprime k a then 1 else 0
  have he : f k = f 0 := by simp [f,Nat.Coprime]
  have hs : (∑ a ∈ Finset.range k, f a) =
      ∑ a ∈ Finset.range k, f (a+1) := by
    have h1 := Finset.sum_range_succ f k
    have h2 := Finset.sum_range_succ' f k
    rw [he] at h1
    omega
  calc
    _ = ∑ a ∈ Finset.range k, f a := by
      change (((Finset.range k).filter (fun a => Nat.Coprime k a)).card : ℤ) =
        ∑ a ∈ Finset.range k, if Nat.Coprime k a then (1:ℤ) else 0
      rw [← Finset.sum_filter]
      simp
    _ = ∑ a ∈ Finset.range k, f (a+1) := hs
    _ = _ := by
      unfold Y_count
      apply Finset.sum_congr rfl
      intro a _
      rw [Y_bit_native _ _ (by omega)]
      simp [f,Nat.Coprime,Nat.gcd_comm]

private theorem native_residue_subset (k : ℕ) (hk : 1 < k) :
    (Finset.range k).filter (fun a => Nat.Coprime k a) ⊆ (Finset.range k).erase 0 := by
  intro a ha
  obtain ⟨hr,hc⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_erase.mpr ⟨?_,hr⟩
  intro h
  subst a
  have he : k=1 := by simpa [Nat.Coprime] using hc
  omega

theorem native_capacity_bound (k : ℕ) (hk : 1 < k) :
    nativeCapacity k ≤ k-1 := by
  rw [native_capacity_read]
  have h := Finset.card_le_card (native_residue_subset k hk)
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (show 0<k by omega)),
      Finset.card_range] at h
  exact h

theorem native_capacity_prime (k : ℕ) (hk : 0 < k) :
    nativeCapacity k = k-1 ↔ Nat.Prime k := by
  by_cases h1 : k=1
  · subst k
    rw [native_capacity_read]
    decide
  have hk' : 1<k := by omega
  let S := (Finset.range k).filter (fun a => Nat.Coprime k a)
  let E := (Finset.range k).erase 0
  have hsubset : S ⊆ E := native_residue_subset k hk'
  have hE : E.card=k-1 := by
    unfold E
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk),Finset.card_range]
  have hS : nativeCapacity k=S.card := native_capacity_read k
  constructor
  · intro h
    have he : S=E := Finset.eq_of_subset_of_card_le hsubset (by rw [← hS,h,hE])
    apply Nat.prime_def_lt.mpr
    refine ⟨by omega,?_⟩
    intro a ha hd
    have ha0 : a≠0 := by
      intro hz
      subst a
      have hz := Nat.zero_dvd.mp hd
      omega
    have hm : a ∈ E := Finset.mem_erase.mpr ⟨ha0,Finset.mem_range.mpr ha⟩
    rw [← he] at hm
    have hc := (Finset.mem_filter.mp hm).2
    have hg := Nat.dvd_gcd hd (dvd_refl a)
    rw [hc.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  · intro hp
    have he : E ⊆ S := by
      intro a ha
      obtain ⟨ha0,har⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_filter.mpr ⟨har,(hp.coprime_iff_not_dvd).mpr ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
      have hlt := Finset.mem_range.mp har
      omega
    rw [hS,Finset.eq_of_subset_of_card_le hsubset (Finset.card_le_card he),hE]

def freshSectors (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 4) ×ˢ ((Finset.range k).filter (fun a => Nat.Coprime k a))

theorem fresh_sectors_card (k : ℕ) : (freshSectors k).card=4*nativeCapacity k := by
  rw [freshSectors,Finset.card_product,Finset.card_range,native_capacity_read]

theorem prime_maximal_birth (k : ℕ) (hk : 0<k) :
    (freshSectors k).card=4*(k-1) ↔ Nat.Prime k := by
  rw [fresh_sectors_card,← native_capacity_prime k hk]
  omega

-- G.16: the modulus is inherited from the frozen Pell return operator.
def orbitModulus (k : ℕ) : ℕ := BridgeX.rootN (2*k)

theorem modulus_coordinates (k : ℕ) :
    (orbitModulus k : ℤ)=2*Phase.q (2*k) := by
  rw [orbitModulus,BridgeX.rootN_eq,MPH_N_even,(Phase.frozen_ladder k).2]

attribute [-instance] Int.instNormedCommRing in
theorem modulus_divisibility (d k : ℕ) (hd : 0<d) :
    orbitModulus d ∣ orbitModulus k ↔ d ∣ k := by
  rw [orbitModulus,orbitModulus,BridgeX.X3_dvd _ _ (by omega)]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    nlinarith only [ha]
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha]; ring⟩

theorem even_tick_order (k : ℕ) (hk : 0<k) :
    orderOf (MPH_modP (orbitModulus k))=2*k :=
  BridgeX.X_full_order (2*k) (by omega)

theorem tick_square_bridge (M : ℕ) :
    Phase.tickMat M ^ 2=MPH_modP M := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Phase.tickMat,MPH_modP,Matrix.mul_apply,Fin.sum_univ_succ]

theorem full_tick_return (k : ℕ) (hk : 0<k) :
    Phase.tickMat (orbitModulus k) ^ (4*k)=1 := by
  rw [show 4*k=2*(2*k) by omega,pow_mul,tick_square_bridge,
    ← even_tick_order k hk,pow_orderOf_eq_one]

theorem full_tick_order (k : ℕ) (hk : 0<k) :
    orderOf (Phase.tickMat (orbitModulus k))=4*k := by
  let T := Phase.tickMat (orbitModulus k)
  let d := orderOf T
  have hret : T^(4*k)=1 := full_tick_return k hk
  have hd : d ∣ 4*k := orderOf_dvd_of_pow_eq_one hret
  have hd0 : 0<d := by
    by_contra hn
    have hz : d=0 := by omega
    rw [hz] at hd
    have he := Nat.zero_dvd.mp hd
    omega
  have hhalf : 2*k ∣ d := by
    rw [← even_tick_order k hk]
    apply orderOf_dvd_of_pow_eq_one
    rw [← tick_square_bridge,← pow_mul,mul_comm 2 d,pow_mul]
    change (T^d)^2=1
    rw [show T^d=1 from pow_orderOf_eq_one T,one_pow]
  obtain ⟨a,ha⟩ := hhalf
  have hle : d≤4*k := Nat.le_of_dvd (by omega) hd
  have ha0 : 0<a := by
    by_contra hn
    have hz : a=0 := by omega
    rw [hz,mul_zero] at ha
    omega
  have ha2 : a≤2 := by
    by_contra hn
    have hb := Nat.mul_le_mul_left (2*k) (show 3≤a by omega)
    rw [← ha] at hb
    omega
  have hcases : a=1 ∨ a=2 := by omega
  rcases hcases with h1 | h2
  · have hde : d=2*k := by simpa [h1] using ha
    have hbad : (MPH_modP (orbitModulus k))^k=1 := by
      rw [← tick_square_bridge,← pow_mul,← hde]
      exact pow_orderOf_eq_one T
    have hx := orderOf_dvd_of_pow_eq_one hbad
    rw [even_tick_order k hk] at hx
    have hy := Nat.le_of_dvd hk hx
    omega
  · change d=4*k
    rw [ha,h2]
    ring

end TASA.GenezeII.Spectrum

#print axioms TASA.GenezeII.Spectrum.rotation_energy
#print axioms TASA.GenezeII.Spectrum.rotation_residual
#print axioms TASA.GenezeII.Spectrum.rational_rotation_unit
#print axioms TASA.GenezeII.Spectrum.w_power
#print axioms TASA.GenezeII.Spectrum.classA_form
#print axioms TASA.GenezeII.Spectrum.classB_form
#print axioms TASA.GenezeII.Spectrum.class_sum
#print axioms TASA.GenezeII.Spectrum.class_product
#print axioms TASA.GenezeII.Spectrum.classA_zero
#print axioms TASA.GenezeII.Spectrum.classB_zero
#print axioms TASA.GenezeII.Spectrum.spectrum_union
#print axioms TASA.GenezeII.Spectrum.spectrum_disjoint
#print axioms TASA.GenezeII.Spectrum.descendant_power
#print axioms TASA.GenezeII.Spectrum.A_inherited
#print axioms TASA.GenezeII.Spectrum.B_inherited_even
#print axioms TASA.GenezeII.Spectrum.B_inherited_odd
#print axioms TASA.GenezeII.Spectrum.common_power_constraint
#print axioms TASA.GenezeII.Spectrum.sameAddress_scale
#print axioms TASA.GenezeII.Spectrum.address_scale_in_range
#print axioms TASA.GenezeII.Spectrum.coprime_minimum_depth
#print axioms TASA.GenezeII.Spectrum.coprime_fresh
#print axioms TASA.GenezeII.Spectrum.common_divisor_earlier
#print axioms TASA.GenezeII.Spectrum.fresh_iff_coprime
#print axioms TASA.GenezeII.Spectrum.sector_address_range
#print axioms TASA.GenezeII.Spectrum.sector_fresh
#print axioms TASA.GenezeII.Spectrum.sector_decomposition
#print axioms TASA.GenezeII.Spectrum.sector_unique
#print axioms TASA.GenezeII.Spectrum.native_bit_iff
#print axioms TASA.GenezeII.Spectrum.native_capacity_read
#print axioms TASA.GenezeII.Spectrum.native_capacity_count
#print axioms TASA.GenezeII.Spectrum.native_capacity_bound
#print axioms TASA.GenezeII.Spectrum.native_capacity_prime
#print axioms TASA.GenezeII.Spectrum.fresh_sectors_card
#print axioms TASA.GenezeII.Spectrum.prime_maximal_birth
#print axioms TASA.GenezeII.Spectrum.modulus_coordinates
#print axioms TASA.GenezeII.Spectrum.modulus_divisibility
#print axioms TASA.GenezeII.Spectrum.even_tick_order
#print axioms TASA.GenezeII.Spectrum.tick_square_bridge
#print axioms TASA.GenezeII.Spectrum.full_tick_return
#print axioms TASA.GenezeII.Spectrum.full_tick_order
