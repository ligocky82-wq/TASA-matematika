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

-- Exact finite addresses of a cyclic matrix orbit.
noncomputable def powerFinEquiv {A : Type*} [Monoid A] (x : A) (n : ℕ)
    [NeZero n] (h : orderOf x=n) : Fin n ≃ Submonoid.powers x :=
  Equiv.ofBijective (fun k : Fin n => powerAt x k.val) (by
    constructor
    · intro i j he
      apply Fin.ext
      have hh := (powerAt_eq_iff x n h i.val j.val).mp he
      change i.val%n=j.val%n at hh
      simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh
    · intro u
      obtain ⟨k,rfl⟩ := powerAt_surjective x u
      exact ⟨⟨k%n,Nat.mod_lt k (NeZero.pos n)⟩,
        (powerAt_eq_iff x n h (k%n) k).mpr (Nat.mod_modEq k n)⟩)

theorem powerFinEquiv_apply {A : Type*} [Monoid A] (x : A) (n : ℕ)
    [NeZero n] (h : orderOf x=n) (k : Fin n) :
    powerFinEquiv x n h k=powerAt x k.val := rfl

-- Transport an address fiber to the actual fiber of a multiplicative reduction.
noncomputable def orbitFiberEquiv {A B : Type*} [Monoid A] [Monoid B]
    (x : A) (y : B) (n d : ℕ) [NeZero n] [NeZero d]
    (hx : orderOf x=n) (hy : orderOf y=d) (hd : d∣n)
    (f : Submonoid.powers x →* Submonoid.powers y)
    (hf : ∀ k : ℕ, f (powerAt x k)=powerAt y k)
    (r : Fin d) : Fin (n/d) ≃ {u : Submonoid.powers x // f u=powerAt y r.val} :=
  (X5_fiberAddress n d hd (NeZero.pos d) r).trans
    (Equiv.ofBijective
      (fun k : {k : Fin n // k.val % d=r.val} =>
        (⟨powerAt x k.val.val,by
          rw [hf]
          apply (powerAt_eq_iff y d hy _ _).mpr
          change k.val.val%d=r.val%d
          rw [Nat.mod_eq_of_lt r.isLt]
          exact k.property⟩ :
          {u : Submonoid.powers x // f u=powerAt y r.val}))
      (by
        constructor
        · intro i j he
          apply Subtype.ext
          apply Fin.ext
          have hh := congrArg Subtype.val he
          have hm := (powerAt_eq_iff x n hx i.val.val j.val.val).mp hh
          change i.val.val%n=j.val.val%n at hm
          simpa only [Nat.mod_eq_of_lt i.val.isLt,Nat.mod_eq_of_lt j.val.isLt] using hm
        · intro u
          let e := powerFinEquiv x n hx
          let k := e.symm u.val
          have hk : powerAt x k.val=u.val := e.apply_symm_apply u.val
          have hred : powerAt y k.val=powerAt y r.val := by
            rw [← hf,hk]
            exact u.property
          have hm := (powerAt_eq_iff y d hy _ _).mp hred
          change k.val%d=r.val%d at hm
          rw [Nat.mod_eq_of_lt r.isLt] at hm
          exact ⟨⟨k,hm⟩,Subtype.ext hk⟩))

theorem orbitFiber_card {A B : Type*} [Monoid A] [Monoid B]
    (x : A) (y : B) (n d : ℕ) [NeZero n] [NeZero d]
    (hx : orderOf x=n) (hy : orderOf y=d) (hd : d∣n)
    (f : Submonoid.powers x →* Submonoid.powers y)
    (hf : ∀ k : ℕ, f (powerAt x k)=powerAt y k) (v : Submonoid.powers y) :
    Nat.card {u : Submonoid.powers x // f u=v}=n/d := by
  let e := powerFinEquiv y d hy
  let r := e.symm v
  have hr : powerAt y r.val=v := e.apply_symm_apply v
  rw [← hr]
  exact (Nat.card_congr (orbitFiberEquiv x y n d hx hy hd f hf r).symm).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])

theorem X5_full_card (n d : ℕ) [NeZero n] [NeZero d] (h : d∣n) (v : G d) :
    Nat.card {u : G n // rho n d h u=v}=n/d :=
  orbitFiber_card _ _ n d (MPH_exact_order n (NeZero.pos n))
    (MPH_exact_order d (NeZero.pos d)) h (rho n d h) (rho_nat n d h) v

theorem X5_half_card (n d : ℕ) [NeZero n] [NeZero d]
    [NeZero (2*n)] [NeZero (2*d)] (h : d∣n) (v : H d) :
    Nat.card {u : H n // rhoHalf n d h u=v}=n/d := by
  have he := orbitFiber_card (halfTick (MPH_N n)) (halfTick (MPH_N d)) (2*n) (2*d)
    (X2_order n (NeZero.pos n)).1 (X2_order d (NeZero.pos d)).1
    (Nat.mul_dvd_mul_left 2 h) (rhoHalf n d h) (rhoHalf_nat n d h) v
  rw [Nat.mul_div_mul_left _ _ (by decide : 0<2)] at he
  exact he

theorem X5_orbit_card (n : ℕ) [NeZero n] [NeZero (2*n)] :
    Nat.card (G n)=n ∧ Nat.card (H n)=2*n := by
  exact ⟨(Nat.card_congr (powerFinEquiv _ n
      (MPH_exact_order n (NeZero.pos n))).symm).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_fin]),
    (Nat.card_congr (powerFinEquiv _ (2*n)
      (X2_order n (NeZero.pos n)).1).symm).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])⟩

theorem X7_zoom_fiber_card (M p : ℕ) [NeZero M] [NeZero (M*p)] (_hp : p.Prime)
    (v : G M) : Nat.card {u : G (M*p) // rho (M*p) M (dvd_mul_right M p) u=v}=p := by
  rw [X5_full_card,Nat.mul_div_cancel_left p (NeZero.pos M)]

#print axioms X5_full_card
#print axioms X5_half_card
#print axioms X5_orbit_card
#print axioms X7_zoom_fiber_card
#print axioms X6_fullIso
#print axioms X5_half_naturality
#print axioms X6_half_reconstruct
#print axioms X6_halfIso
#print axioms X6_half_coprime_phase

end TASAAppendixX
