import TASAAppendixX.GenerativeIso

namespace TASAAppendixX
open TASA

-- The compatible pairs form a submonoid with componentwise multiplication.
def compatiblePairs {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
    (f : A →* C) (g : B →* C) : Submonoid (A × B) where
  carrier := {u | f u.1=g u.2}
  one_mem' := by change f 1=g 1; rw [map_one,map_one]
  mul_mem' := by
    intro u v hu hv
    change f u.1=g u.2 at hu
    change f v.1=g v.2 at hv
    change f (u.1*v.1)=g (u.2*v.2)
    rw [map_mul,map_mul,hu,hv]

def pairReduction {A B C D : Type*} [Monoid A] [Monoid B] [Monoid C] [Monoid D]
    (f : A →* C) (g : B →* C) (l : D →* A) (r : D →* B)
    (h : ∀ w, f (l w)=g (r w)) : D →* compatiblePairs f g where
  toFun w := ⟨(l w,r w),h w⟩
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (map_one l) (map_one r)
  map_mul' u v := by
    apply Subtype.ext
    exact Prod.ext (map_mul l u v) (map_mul r u v)

theorem pairReduction_bijective {A B C D : Type*} [Monoid A] [Monoid B]
    [Monoid C] [Monoid D] (f : A →* C) (g : B →* C) (l : D →* A)
    (r : D →* B) (h : ∀ w, f (l w)=g (r w))
    (hr : ∀ u v, f u=g v → ∃! w : D, l w=u ∧ r w=v) :
    Function.Bijective (pairReduction f g l r h) := by
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    change (l x,r x)=(l y,r y) at hh
    obtain ⟨w,_,hw⟩ := hr (l x) (r x) (h x)
    exact (hw x ⟨rfl,rfl⟩).trans
      (hw y ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm⟩).symm
  · rintro ⟨⟨u,v⟩,huv⟩
    obtain ⟨w,hw,_⟩ := hr u v huv
    exact ⟨w,Subtype.ext (Prod.ext hw.1 hw.2)⟩

noncomputable def pairIso {A B C D : Type*} [Monoid A] [Monoid B]
    [Monoid C] [Monoid D] (f : A →* C) (g : B →* C) (l : D →* A)
    (r : D →* B) (h : ∀ w, f (l w)=g (r w))
    (hr : ∀ u v, f u=g v → ∃! w : D, l w=u ∧ r w=v) :
    D ≃* compatiblePairs f g :=
  MulEquiv.ofBijective (pairReduction f g l r h)
    (pairReduction_bijective f g l r h hr)

-- The full-tick isomorphism is literally induced by the two matrix reductions.
noncomputable def X6_fullIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)] :
    G (Nat.lcm a b) ≃* compatiblePairs
      (rho a (Nat.gcd a b) (Nat.gcd_dvd_left a b))
      (rho b (Nat.gcd a b) (Nat.gcd_dvd_right a b)) :=
  pairIso _ _ (rho (Nat.lcm a b) a (Nat.dvd_lcm_left a b))
    (rho (Nat.lcm a b) b (Nat.dvd_lcm_right a b))
    (fun w => (X5_comp _ _ _ _ _ w).trans (X5_comp _ _ _ _ _ w).symm)
    (X6_reconstruct a b)

theorem matrixReduction_T (m n : ℕ) (h : m∣n) :
    matrixReduction m n h (halfTick n)=halfTick m := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _
  · change (ZMod.castHom h (ZMod m)) 2=2
    exact map_natCast _ 2
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _

def rhoHalf (n d : ℕ) (h : d∣n) : H n →* H d :=
  reducePowers (matrixReduction (MPH_N d) (MPH_N n) (GC_N_dvd d n h)).toMonoidHom
    _ _ (matrixReduction_T _ _ _)

theorem rhoHalf_nat (n d : ℕ) (h : d∣n) (k : ℕ) :
    rhoHalf n d h (powerAt (halfTick (MPH_N n)) k)=
      powerAt (halfTick (MPH_N d)) k :=
  reducePowers_nat _ _ _ _ k

theorem X5_half_surjective (n d : ℕ) (h : d∣n) : Function.Surjective (rhoHalf n d h) := by
  intro u
  obtain ⟨k,rfl⟩ := powerAt_surjective (halfTick (MPH_N d)) u
  exact ⟨powerAt (halfTick (MPH_N n)) k,rhoHalf_nat n d h k⟩

theorem X5_half_comp (n d c : ℕ) (hd : d∣n) (hc : c∣d) (u : H n) :
    rhoHalf d c hc (rhoHalf n d hd u)=rhoHalf n c (dvd_trans hc hd) u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (halfTick (MPH_N n)) u
  rw [rhoHalf_nat,rhoHalf_nat,rhoHalf_nat]

theorem X5_half_naturality (n d : ℕ) [NeZero n] [NeZero d]
    [NeZero (2*n)] [NeZero (2*d)] (h : d∣n) (k : ℕ) :
    rhoHalf n d h (Theta n (Multiplicative.ofAdd (k : ZMod (2*n)))) =
      Theta d (Multiplicative.ofAdd (k : ZMod (2*d))) := by
  change rhoHalf n d h (cyclicIso _ (2*n) _ (Multiplicative.ofAdd (k : ZMod (2*n)))) =
    cyclicIso _ (2*d) _ (Multiplicative.ofAdd (k : ZMod (2*d)))
  rw [cyclicIso_nat,cyclicIso_nat,rhoHalf_nat]

theorem H_address_eq (n : ℕ) [NeZero n] [NeZero (2*n)] (i j : ℕ) :
    powerAt (halfTick (MPH_N n)) i=powerAt (halfTick (MPH_N n)) j ↔
      i ≡ j [MOD (2*n)] :=
  powerAt_eq_iff _ (2*n) (X2_order n (NeZero.pos n)).1 i j

theorem X6_half_reconstruct (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    [NeZero (2*a)] [NeZero (2*b)] [NeZero (2*Nat.gcd a b)]
    [NeZero (2*Nat.lcm a b)] (u : H a) (v : H b)
    (h : rhoHalf a (Nat.gcd a b) (Nat.gcd_dvd_left a b) u =
      rhoHalf b (Nat.gcd a b) (Nat.gcd_dvd_right a b) v) :
    ∃! w : H (Nat.lcm a b),
      rhoHalf (Nat.lcm a b) a (Nat.dvd_lcm_left a b) w=u ∧
      rhoHalf (Nat.lcm a b) b (Nat.dvd_lcm_right a b) w=v := by
  obtain ⟨i,rfl⟩ := powerAt_surjective (halfTick (MPH_N a)) u
  obtain ⟨j,rfl⟩ := powerAt_surjective (halfTick (MPH_N b)) v
  rw [rhoHalf_nat,rhoHalf_nat] at h
  have hc := (H_address_eq (Nat.gcd a b) i j).mp h
  have hc' : i ≡ j [MOD Nat.gcd (2*a) (2*b)] := by
    rw [Nat.gcd_mul_left]
    exact hc
  let k := Nat.chineseRemainder' hc'
  refine ⟨powerAt (halfTick (MPH_N (Nat.lcm a b))) k.val,?_,?_⟩
  · constructor
    · exact (rhoHalf_nat (Nat.lcm a b) a (Nat.dvd_lcm_left a b) k.val).trans
        ((H_address_eq a _ _).mpr k.property.1)
    · exact (rhoHalf_nat (Nat.lcm a b) b (Nat.dvd_lcm_right a b) k.val).trans
        ((H_address_eq b _ _).mpr k.property.2)
  · intro w hw
    obtain ⟨l,rfl⟩ := powerAt_surjective (halfTick (MPH_N (Nat.lcm a b))) w
    rw [rhoHalf_nat,rhoHalf_nat] at hw
    apply (H_address_eq (Nat.lcm a b) _ _).mpr
    have hh := Nat.mod_lcm
      (((H_address_eq a _ _).mp hw.1).trans k.property.1.symm)
      (((H_address_eq b _ _).mp hw.2).trans k.property.2.symm)
    rwa [Nat.lcm_mul_left] at hh

noncomputable def X6_halfIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    [NeZero (2*a)] [NeZero (2*b)] [NeZero (2*Nat.gcd a b)]
    [NeZero (2*Nat.lcm a b)] :
    H (Nat.lcm a b) ≃* compatiblePairs
      (rhoHalf a (Nat.gcd a b) (Nat.gcd_dvd_left a b))
      (rhoHalf b (Nat.gcd a b) (Nat.gcd_dvd_right a b)) :=
  pairIso _ _ (rhoHalf (Nat.lcm a b) a (Nat.dvd_lcm_left a b))
    (rhoHalf (Nat.lcm a b) b (Nat.dvd_lcm_right a b))
    (fun w => (X5_half_comp _ _ _ _ _ w).trans (X5_half_comp _ _ _ _ _ w).symm)
    (X6_half_reconstruct a b)

-- The common half-tick retains the parity even for coprime indices.
theorem X6_half_coprime_phase (a b : ℕ) (hc : Nat.Coprime a b) (i j : ℕ) :
    (i ≡ j [MOD Nat.gcd (2*a) (2*b)]) ↔ i ≡ j [MOD 2] := by
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

#print axioms X6_fullIso
#print axioms X5_half_naturality
#print axioms X6_half_reconstruct
#print axioms X6_halfIso
#print axioms X6_half_coprime_phase

end TASAAppendixX
