import TASAAppendixX.TemporalDuality

namespace TASAAppendixX
open TASA

-- The finite cyclic orbit is represented as the submonoid of powers.
-- Its multiplication is the original matrix multiplication.
def powerAt {A : Type*} [Monoid A] (x : A) (k : ℕ) :
    Submonoid.powers x := ⟨x^k, ⟨k,rfl⟩⟩

theorem powerAt_mul {A : Type*} [Monoid A] (x : A) (i j : ℕ) :
    powerAt x (i+j) = powerAt x i * powerAt x j := by
  apply Subtype.ext
  exact pow_add x i j

theorem powerAt_surjective {A : Type*} [Monoid A] (x : A) :
    Function.Surjective (powerAt x) := by
  rintro ⟨y,⟨k,hk⟩⟩
  exact ⟨k, Subtype.ext hk⟩

-- X.4, uniform in both the half-tick and the full-tick.
def cyclicHom {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x = n) : Multiplicative (ZMod n) →* Submonoid.powers x where
  toFun k := powerAt x (Multiplicative.toAdd k).val
  map_one' := by
    apply Subtype.ext
    change x ^ (0 : ZMod n).val = 1
    simp
  map_mul' k l := by
    apply Subtype.ext
    change x ^ ((Multiplicative.toAdd k + Multiplicative.toAdd l).val) =
      x ^ (Multiplicative.toAdd k).val * x ^ (Multiplicative.toAdd l).val
    rw [ZMod.val_add, ← pow_add]
    simpa only [h] using pow_mod_orderOf x
      ((Multiplicative.toAdd k).val + (Multiplicative.toAdd l).val)

theorem cyclicHom_nat {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (k : ℕ) :
    cyclicHom x n h (Multiplicative.ofAdd (k : ZMod n)) = powerAt x k := by
  apply Subtype.ext
  change x ^ (k : ZMod n).val = x ^ k
  rw [ZMod.val_natCast]
  simpa only [h] using pow_mod_orderOf x k

theorem cyclicHom_bijective {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) : Function.Bijective (cyclicHom x n h) := by
  constructor
  · intro k l he
    have hh := congrArg Subtype.val he
    change x ^ (Multiplicative.toAdd k).val = x ^ (Multiplicative.toAdd l).val at hh
    have hk : (Multiplicative.toAdd k).val ∈ Set.Iio (orderOf x) := by
      rw [h]
      exact ZMod.val_lt _
    have hl : (Multiplicative.toAdd l).val ∈ Set.Iio (orderOf x) := by
      rw [h]
      exact ZMod.val_lt _
    have hi : Set.InjOn (fun i : ℕ => x^i) (Set.Iio (orderOf x)) :=
      pow_injOn_Iio_orderOf
    change Multiplicative.toAdd k = Multiplicative.toAdd l
    exact ZMod.val_injective n (hi hk hl hh)
  · intro y
    obtain ⟨k,rfl⟩ := powerAt_surjective x y
    exact ⟨Multiplicative.ofAdd (k : ZMod n),cyclicHom_nat x n h k⟩

noncomputable def cyclicIso {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) : Multiplicative (ZMod n) ≃* Submonoid.powers x :=
  MulEquiv.ofBijective (cyclicHom x n h) (cyclicHom_bijective x n h)

theorem cyclicIso_nat {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (k : ℕ) :
    cyclicIso x n h (Multiplicative.ofAdd (k : ZMod n)) = powerAt x k :=
  cyclicHom_nat x n h k

theorem powerAt_eq_iff {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (i j : ℕ) :
    powerAt x i = powerAt x j ↔ i ≡ j [MOD n] := by
  rw [← cyclicIso_nat x n h i, ← cyclicIso_nat x n h j]
  constructor
  · intro he
    have hh := (cyclicIso x n h).injective he
    exact (ZMod.natCast_eq_natCast_iff i j n).mp hh
  · intro he
    have hh := (ZMod.natCast_eq_natCast_iff i j n).mpr he
    exact congrArg (fun z : ZMod n => cyclicIso x n h (Multiplicative.ofAdd z)) hh

abbrev G (n : ℕ) := Submonoid.powers (MPH_modP (MPH_N n))
abbrev H (n : ℕ) := Submonoid.powers (halfTick (MPH_N n))

noncomputable def Psi (n : ℕ) [NeZero n] : Multiplicative (ZMod n) ≃* G n :=
  cyclicIso _ n (MPH_exact_order n (NeZero.pos n))

noncomputable def Theta (n : ℕ) [NeZero n] [NeZero (2*n)] :
    Multiplicative (ZMod (2*n)) ≃* H n :=
  cyclicIso _ (2*n) (X2_order n (NeZero.pos n)).1

theorem X4_tick (n : ℕ) [NeZero n] (k : ZMod n) :
    Psi n (Multiplicative.ofAdd (k+1)) =
      Psi n (Multiplicative.ofAdd 1) * Psi n (Multiplicative.ofAdd k) := by
  rw [add_comm k 1]
  exact map_mul (Psi n) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd k)

theorem X4_even_embedding (n k : ℕ) :
    halfTick (MPH_N n)^(2*k) = MPH_modP (MPH_N n)^k := by
  rw [pow_mul,halfTick_sq]

-- X.5: actual reduction of the matrix coefficients, not only a relabeling.
def matrixReduction (m n : ℕ) (h : m ∣ n) :
    Matrix (Fin 2) (Fin 2) (ZMod n) →+* Matrix (Fin 2) (Fin 2) (ZMod m) :=
  (ZMod.castHom h (ZMod m)).mapMatrix

theorem matrixReduction_P (m n : ℕ) (h : m ∣ n) :
    matrixReduction m n h (MPH_modP n) = MPH_modP m := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (ZMod.castHom h (ZMod m)) 3 = 3
    exact map_natCast _ 3
  · change (ZMod.castHom h (ZMod m)) 4 = 4
    exact map_natCast _ 4
  · change (ZMod.castHom h (ZMod m)) 2 = 2
    exact map_natCast _ 2
  · change (ZMod.castHom h (ZMod m)) 3 = 3
    exact map_natCast _ 3

def reducePowers {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (x : A) (y : B) (h : f x = y) : Submonoid.powers x →* Submonoid.powers y where
  toFun u := ⟨f u.val, by
    obtain ⟨k,hk⟩ := u.property
    refine ⟨k, ?_⟩
    change y^k = f u.val
    change x^k = u.val at hk
    calc
      y^k = (f x)^k := by rw [h]
      _ = f (x^k) := (map_pow f x k).symm
      _ = f u.val := congrArg f hk⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' u v := Subtype.ext (map_mul f u.val v.val)

theorem reducePowers_nat {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (x : A) (y : B) (h : f x=y) (k : ℕ) :
    reducePowers f x y h (powerAt x k) = powerAt y k := by
  apply Subtype.ext
  change f (x^k) = y^k
  rw [map_pow,h]

def rho (n d : ℕ) (h : d ∣ n) : G n →* G d :=
  reducePowers (matrixReduction (MPH_N d) (MPH_N n) (GC_N_dvd d n h)).toMonoidHom
    _ _ (matrixReduction_P _ _ _)

theorem rho_nat (n d : ℕ) (h : d ∣ n) (k : ℕ) :
    rho n d h (powerAt (MPH_modP (MPH_N n)) k) =
      powerAt (MPH_modP (MPH_N d)) k :=
  reducePowers_nat _ _ _ _ k

theorem X5_surjective (n d : ℕ) (h : d ∣ n) :
    Function.Surjective (rho n d h) := by
  intro u
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N d)) u
  exact ⟨powerAt (MPH_modP (MPH_N n)) k,rho_nat n d h k⟩

theorem X5_comp (n d c : ℕ) (hd : d ∣ n) (hc : c ∣ d) (u : G n) :
    rho d c hc (rho n d hd u) = rho n c (dvd_trans hc hd) u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
  rw [rho_nat,rho_nat,rho_nat]

theorem X5_identity (n : ℕ) (u : G n) :
    rho n n (dvd_refl n) u = u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
  exact rho_nat n n (dvd_refl n) k

theorem X5_naturality (n d : ℕ) [NeZero n] [NeZero d] (h : d ∣ n) (k : ℕ) :
    rho n d h (Psi n (Multiplicative.ofAdd (k : ZMod n))) =
      Psi d (Multiplicative.ofAdd (k : ZMod d)) := by
  change rho n d h (cyclicIso _ n _ (Multiplicative.ofAdd (k : ZMod n))) =
    cyclicIso _ d _ (Multiplicative.ofAdd (k : ZMod d))
  rw [cyclicIso_nat,cyclicIso_nat,rho_nat]

-- X.5: an exact finite address for every member of a fiber.
noncomputable def X5_fiberAddress (n d : ℕ) (hd : d ∣ n)
    (hpos : 0 < d) (r : Fin d) :
    Fin (n/d) ≃ {k : Fin n // k.val % d = r.val} where
  toFun j := ⟨⟨r.val+d*j.val, by
    calc
      r.val+d*j.val < d+d*j.val := Nat.add_lt_add_right r.isLt _
      _ = d*(j.val+1) := by ring
      _ ≤ d*(n/d) := Nat.mul_le_mul_left d j.isLt
      _ = n := Nat.mul_div_cancel' hd⟩, by
        change (r.val+d*j.val)%d=r.val
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]⟩
  invFun k := ⟨k.val.val/d, by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [Nat.div_mul_cancel hd]
    exact k.val.isLt⟩
  left_inv j := by
    apply Fin.ext
    change (r.val+d*j.val)/d=j.val
    rw [Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt r.isLt,zero_add]
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    change r.val+d*(k.val.val/d)=k.val.val
    calc
      r.val+d*(k.val.val/d) = k.val.val % d + d*(k.val.val/d) :=
        congrArg (fun t : ℕ => t+d*(k.val.val/d)) k.property.symm
      _ = k.val.val := Nat.mod_add_div _ _

-- The geometric K20 quotient is a reduction of the same closing orbit.
theorem X5_phase_bridge (k : ZMod 6) :
    matrixReduction 5 (MPH_N 6) (by decide)
      (MPH_modP (MPH_N 6)^k.val) = K20_matrixPower k := by
  rw [map_pow,matrixReduction_P]
  rfl

theorem X5_phase_readout (k : ZMod 6) :
    areaMod 5 (pOrbit 5 k.val) =
      (if K20_reduce k=0 then 0 else if K20_reduce k=1 then 2 else 3) :=
  K20_areaFactors k

-- X.6: compatible addresses have exactly one simultaneous address modulo lcm.
theorem X6_address_CRT (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (r : Fin a) (s : Fin b) (h : r.val ≡ s.val [MOD Nat.gcd a b]) :
    ∃! k : Fin (Nat.lcm a b), k.val % a = r.val ∧ k.val % b = s.val := by
  let k := Nat.chineseRemainder' h
  have hk := k.property
  have hka : k.val % a = r.val := by
    have hh : k.val % a = r.val % a := hk.1
    exact hh.trans (Nat.mod_eq_of_lt r.isLt)
  have hkb : k.val % b = s.val := by
    have hh : k.val % b = s.val % b := hk.2
    exact hh.trans (Nat.mod_eq_of_lt s.isLt)
  refine ⟨⟨k.val,Nat.chineseRemainder'_lt_lcm h ha.ne' hb.ne'⟩,?_,?_⟩
  · constructor
    · change k.val%a=r.val
      exact hka
    · change k.val%b=s.val
      exact hkb
  · intro j hj
    apply Fin.ext
    have hja : j.val ≡ k.val [MOD a] := by
      change j.val % a = k.val % a
      exact hj.1.trans hka.symm
    have hjb : j.val ≡ k.val [MOD b] := by
      change j.val % b = k.val % b
      exact hj.2.trans hkb.symm
    have hl := Nat.mod_lcm hja hjb
    change j.val % Nat.lcm a b = k.val % Nat.lcm a b at hl
    rwa [Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt (Nat.chineseRemainder'_lt_lcm h ha.ne' hb.ne')] at hl

-- Equality of actual matrix powers is exactly congruence of their addresses.
theorem G_address_eq (n : ℕ) [NeZero n] (i j : ℕ) :
    powerAt (MPH_modP (MPH_N n)) i = powerAt (MPH_modP (MPH_N n)) j ↔
      i ≡ j [MOD n] :=
  powerAt_eq_iff _ n (MPH_exact_order n (NeZero.pos n)) i j

-- The full-tick fiber-product reconstruction, with existence and uniqueness
-- stated directly on the two matrix reductions.
theorem X6_reconstruct (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    (u : G a) (v : G b)
    (h : rho a (Nat.gcd a b) (Nat.gcd_dvd_left a b) u =
      rho b (Nat.gcd a b) (Nat.gcd_dvd_right a b) v) :
    ∃! w : G (Nat.lcm a b),
      rho (Nat.lcm a b) a (Nat.dvd_lcm_left a b) w = u ∧
      rho (Nat.lcm a b) b (Nat.dvd_lcm_right a b) w = v := by
  obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N a)) u
  obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N b)) v
  rw [rho_nat,rho_nat] at h
  have hc := (G_address_eq (Nat.gcd a b) i j).mp h
  let k := Nat.chineseRemainder' hc
  refine ⟨powerAt (MPH_modP (MPH_N (Nat.lcm a b))) k.val,?_,?_⟩
  · constructor
    · exact (rho_nat (Nat.lcm a b) a (Nat.dvd_lcm_left a b) k.val).trans
        ((G_address_eq a _ _).mpr k.property.1)
    · exact (rho_nat (Nat.lcm a b) b (Nat.dvd_lcm_right a b) k.val).trans
        ((G_address_eq b _ _).mpr k.property.2)
  · intro w hw
    obtain ⟨l,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (Nat.lcm a b))) w
    rw [rho_nat,rho_nat] at hw
    apply (G_address_eq (Nat.lcm a b) _ _).mpr
    exact Nat.mod_lcm
      (((G_address_eq a _ _).mp hw.1).trans k.property.1.symm)
      (((G_address_eq b _ _).mp hw.2).trans k.property.2.symm)

#print axioms cyclicIso
#print axioms X4_tick
#print axioms X4_even_embedding
#print axioms X5_naturality
#print axioms X5_fiberAddress
#print axioms X5_phase_bridge
#print axioms X6_address_CRT
#print axioms X6_reconstruct

end TASAAppendixX
