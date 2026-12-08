import TASAAppendixX.PrimitiveOrbit

namespace TASAAppendixX
open TASA

-- The full tick is embedded by equality of the original matrices.
def X4_evenHom (n : ℕ) : G n →* H n where
  toFun u := ⟨u.val, by
    obtain ⟨k,hk⟩ := u.property
    exact ⟨2*k,(X4_even_embedding n k).trans hk⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem X4_evenHom_injective (n : ℕ) : Function.Injective (X4_evenHom n) := by
  intro u v h
  have hv := congrArg (fun w : H n => w.val) h
  exact Subtype.ext hv

theorem X4_evenHom_power (n k : ℕ) :
    X4_evenHom n (powerAt (MPH_modP (MPH_N n)) k) =
      powerAt (halfTick (MPH_N n)) (2*k) := by
  apply Subtype.ext
  exact (X4_even_embedding n k).symm

-- For coprime full-tick indices the compatibility constraint disappears.
def coprimeReduction (a b : ℕ) : G (a*b) →* G a × G b where
  toFun u := (rho (a*b) a (dvd_mul_right a b) u,
    rho (a*b) b (dvd_mul_left b a) u)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' u v := Prod.ext (map_mul _ u v) (map_mul _ u v)

theorem coprimeReduction_bijective (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (a*b)] (hc : Nat.Coprime a b) :
    Function.Bijective (coprimeReduction a b) := by
  constructor
  · intro u v he
    obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (a*b))) u
    obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (a*b))) v
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    change rho (a*b) a (dvd_mul_right a b) (powerAt _ i) =
      rho (a*b) a (dvd_mul_right a b) (powerAt _ j) at ha
    change rho (a*b) b (dvd_mul_left b a) (powerAt _ i) =
      rho (a*b) b (dvd_mul_left b a) (powerAt _ j) at hb
    rw [rho_nat,rho_nat] at ha hb
    exact (G_address_eq (a*b) i j).mpr
      ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(G_address_eq a i j).mp ha,(G_address_eq b i j).mp hb⟩)
  · rintro ⟨u,v⟩
    obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N a)) u
    obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N b)) v
    let k := Nat.chineseRemainder hc i j
    refine ⟨powerAt (MPH_modP (MPH_N (a*b))) k.val,?_⟩
    apply Prod.ext
    · change rho (a*b) a (dvd_mul_right a b) (powerAt _ k.val)=powerAt _ i
      rw [rho_nat]
      exact (G_address_eq a _ _).mpr k.property.1
    · change rho (a*b) b (dvd_mul_left b a) (powerAt _ k.val)=powerAt _ j
      rw [rho_nat]
      exact (G_address_eq b _ _).mpr k.property.2

noncomputable def X6_coprimeIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (a*b)] (hc : Nat.Coprime a b) :
    G (a*b) ≃* G a × G b :=
  MulEquiv.ofBijective (coprimeReduction a b) (coprimeReduction_bijective a b hc)

-- The removed lift has order M, not merely an order smaller than M*p.
theorem X7_removed_order (M p a : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (ha : Nat.Coprime M a) (hd : p∣a) :
    orderOf (powerAt (MPH_modP (MPH_N (M*p))) a)=M := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Nat.Coprime M k := (Nat.coprime_mul_iff_right.mp ha).2
  rw [X7_order_address]
  have hg : Nat.gcd (M*p) (p*k)=p := by
    rw [Nat.mul_comm M p,Nat.gcd_mul_left,hk.gcd_eq_one,mul_one]
  rw [hg,Nat.mul_comm M p,Nat.mul_div_cancel_left M hp.pos]

theorem X7_unique_order_M (M p : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (hc : Nat.Coprime M p) (r : Fin M)
    (hr : Nat.Coprime M r.val) :
    ∃! k : Fin (M*p), k.val%M=r.val ∧
      orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)=M := by
  obtain ⟨k,hk,huniq⟩ := X7_unique_nonprimitive_address M p hp hc r hr
  have hM : M < M*p := by
    have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt (NeZero.pos M)
    simpa using hh
  have he : ∀ l : Fin (M*p), l.val%M=r.val → Nat.Coprime M l.val := by
    intro l hl
    have hg : Nat.gcd M l.val=Nat.gcd M r.val := by
      calc
        Nat.gcd M l.val=Nat.gcd (l.val%M) M := by rw [← Nat.gcd_rec M l.val]
        _=Nat.gcd M r.val := by rw [hl,Nat.gcd_comm]
    exact hg.trans hr
  have hd : p∣k.val := by
    by_contra h
    apply hk.2
    exact (X7_primitive_iff (M*p) k.val).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨he k hk.1,hp.coprime_iff_not_dvd.mpr h⟩)
  refine ⟨k,⟨hk.1,X7_removed_order M p k.val hp (he k hk.1) hd⟩,?_⟩
  intro l hl
  exact huniq l ⟨hl.1,by rw [hl.2]; exact ne_of_lt hM⟩

-- Vacancy and determinant are integer consequences of the retained count.
def vacant (M : ℕ) : ℤ := (M : ℤ)-((retained M).card : ℤ)

theorem X7_vacant_nonnegative (M : ℕ) : 0 ≤ vacant M := by
  have h : (retained M).card ≤ M := by
    have hh := Finset.card_le_card (Finset.filter_subset
      (fun a => Nat.gcd (MPH_N a) (MPH_N M)=2) (Finset.range M))
    simpa [retained] using hh
  unfold vacant
  omega

theorem X7_vacant_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    vacant (M*p)=(p : ℤ)*vacant M+((retained M).card : ℤ) := by
  have h := X7_count_zoom M p hM hp hc
  have hh : ((retained (M*p)).card : ℤ) =
      ((p : ℤ)-1)*((retained M).card : ℤ) := by
    rw [h,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  unfold vacant
  push_cast
  rw [hh]
  ring

theorem X7_determinant_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    area ((M : ℤ),((retained M).card : ℤ))
      (((M*p : ℕ) : ℤ),((retained (M*p)).card : ℤ)) =
        -(M : ℤ)*((retained M).card : ℤ) := by
  have h := X7_count_zoom M p hM hp hc
  have hh : ((retained (M*p)).card : ℤ) =
      ((p : ℤ)-1)*((retained M).card : ℤ) := by
    rw [h,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  unfold area
  dsimp
  push_cast
  rw [hh]
  ring

-- Equivalent prime criterion on the actual finite matrix powers.
theorem X8_prime_maximal_order (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    n.Prime ↔ ∀ u : G n, u≠1 → orderOf u=n := by
  constructor
  · intro hp u hu
    obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
    have hd := orderOf_pow_dvd (x := MPH_modP (MPH_N n)) k
    have hd' : orderOf (powerAt (MPH_modP (MPH_N n)) k) ∣ n := by
      rw [← orderOf_submonoid]
      change orderOf (MPH_modP (MPH_N n)^k) ∣ n
      simpa only [MPH_exact_order n (NeZero.pos n)] using hd
    rcases (Nat.dvd_prime hp).mp hd' with he | he
    · exact False.elim (hu (orderOf_eq_one_iff.mp he))
    · exact he
  · intro h
    apply (X8_prime_return n hn).mpr
    intro d hd hdiv
    have hdvd := (X3_dvd_iff d n (by omega)).mp hdiv
    let g : G n := powerAt (MPH_modP (MPH_N n)) (n/d)
    have hg : orderOf g=d := by
      rw [← orderOf_submonoid]
      change orderOf (MPH_modP (MPH_N n)^(n/d))=d
      have hh := orderOf_pow_orderOf_div
        (x := MPH_modP (MPH_N n)) (n := d)
        (by rw [MPH_exact_order n (NeZero.pos n)]; exact NeZero.ne n)
        (by rwa [MPH_exact_order n (NeZero.pos n)])
      simpa only [MPH_exact_order n (NeZero.pos n)] using hh
    have hg1 : g≠1 := by
      intro he
      rw [he,orderOf_one] at hg
      omega
    exact hg.symm.trans (h g hg1)

#print axioms X4_evenHom_injective
#print axioms X6_coprimeIso
#print axioms X7_unique_order_M
#print axioms X7_vacant_zoom
#print axioms X7_determinant_zoom
#print axioms X8_prime_maximal_order

end TASAAppendixX
