import TASAAppendixX.GenerativeComposition
import TASAAppendixX.PrimeZoom
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace TASAAppendixX
open TASA

theorem finiteOrbit (n : ℕ) [NeZero n] : IsOfFinOrder (MPH_modP (MPH_N n)) := by
  rw [← orderOf_pos_iff,MPH_exact_order n (NeZero.pos n)]
  exact NeZero.pos n

theorem X7_order_address (n : ℕ) [NeZero n] (a : ℕ) :
    orderOf (powerAt (MPH_modP (MPH_N n)) a)=n/Nat.gcd n a := by
  rw [← orderOf_submonoid]
  change orderOf (MPH_modP (MPH_N n)^a)=n/Nat.gcd n a
  rw [(finiteOrbit n).orderOf_pow,MPH_exact_order n (NeZero.pos n)]

theorem X7_primitive_iff (n : ℕ) [NeZero n] (a : ℕ) :
    orderOf (powerAt (MPH_modP (MPH_N n)) a)=n ↔ Nat.Coprime n a := by
  rw [X7_order_address]
  change n/Nat.gcd n a=n ↔ Nat.gcd n a=1
  constructor
  · intro h
    have hh := Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
    rw [h] at hh
    have hn := NeZero.pos n
    nlinarith
  · intro h
    rw [h,Nat.div_one]

theorem X7_pell_primitive (n : ℕ) [NeZero n] (a : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N n)=2 ↔
      orderOf (powerAt (MPH_modP (MPH_N n)) a)=n :=
  (pell_survives_iff n a (NeZero.pos n)).trans (X7_primitive_iff n a).symm

-- The same unique removed address is characterized by loss of maximal order.
theorem X7_unique_nonprimitive_address (M p : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (hc : Nat.Coprime M p) (r : Fin M)
    (hr : Nat.Coprime M r.val) :
    ∃! k : Fin (M*p), k.val%M=r.val ∧
      orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)≠M*p := by
  have he : ∀ k : Fin (M*p), k.val%M=r.val →
      (orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)≠M*p ↔ p∣k.val) := by
    intro k hk
    have hg : Nat.gcd M k.val=Nat.gcd M r.val := by
      calc
        Nat.gcd M k.val=Nat.gcd (k.val%M) M := by rw [← Nat.gcd_rec M k.val]
        _=Nat.gcd M r.val := by rw [hk,Nat.gcd_comm]
    have hco : Nat.Coprime M k.val := hg.trans hr
    rw [ne_eq,X7_primitive_iff,Nat.coprime_mul_iff_left]
    rw [hp.coprime_iff_not_dvd]
    tauto
  obtain ⟨k,hk,huniq⟩ := X7_unique_removed_lift M p (NeZero.pos M) hp hc r
  exact ⟨k,⟨hk.1,(he k hk.1).mpr hk.2⟩,
    fun j hj => huniq j ⟨hj.1,(he j hj.1).mp hj.2⟩⟩

-- Cardinality of the primitive orbit subset, with a genuine finite equivalence.
noncomputable def primitiveAddressEquiv (n : ℕ) [NeZero n] :
    {a : Fin n // Nat.Coprime n a.val} ≃ {u : G n // orderOf u=n} :=
  Equiv.ofBijective
    (fun a => (⟨powerAt (MPH_modP (MPH_N n)) a.val.val,
      (X7_primitive_iff n a.val.val).mpr a.property⟩ : {u : G n // orderOf u=n}))
    (by
      constructor
      · intro a b he
        apply Subtype.ext
        apply Fin.ext
        have hh := (G_address_eq n a.val.val b.val.val).mp (congrArg Subtype.val he)
        change a.val.val%n=b.val.val%n at hh
        simpa only [Nat.mod_eq_of_lt a.val.isLt,Nat.mod_eq_of_lt b.val.isLt] using hh
      · intro u
        let e := powerFinEquiv (MPH_modP (MPH_N n)) n (MPH_exact_order n (NeZero.pos n))
        let a := e.symm u.val
        have ha : powerAt (MPH_modP (MPH_N n)) a.val=u.val := e.apply_symm_apply u.val
        have hc : Nat.Coprime n a.val := (X7_primitive_iff n a.val).mp (by rw [ha]; exact u.property)
        exact ⟨⟨a,hc⟩,Subtype.ext ha⟩)

-- The actual matrix orbit carries a group structure from its finite order.
noncomputable abbrev orbitGroup (n : ℕ) [NeZero n] : Group (G n) :=
  Submonoid.groupPowers (x := MPH_modP (MPH_N n)) (NeZero.pos n) (by
    exact (orderOf_dvd_iff_pow_eq_one).mp (by rw [MPH_exact_order n (NeZero.pos n)]))

-- Work generically with one coherent group instance before specializing to matrices.
theorem prime_subgroups_of_generator {A : Type*} [Group A] (n : ℕ)
    (hn : 2 ≤ n) (g : A) (hcard : Nat.card A = n) (hg : orderOf g = n) :
    n.Prime ↔ ∀ S : Subgroup A, S = ⊥ ∨ S = ⊤ := by
  constructor
  · intro hp S
    letI : Fact (Nat.card A).Prime := ⟨by rwa [hcard]⟩
    exact S.eq_bot_or_eq_top_of_prime_card
  · intro hall
    apply (X8_prime_return n hn).mpr
    intro d hd hdiv
    have hdvd := (X3_dvd_iff d n (by omega)).mp hdiv
    let u := g ^ (n / d)
    have hu : orderOf u = d := by
      have hh := orderOf_pow_orderOf_div (x := g) (n := d)
        (by rw [hg]; omega) (by rwa [hg])
      simpa only [hg,u] using hh
    rcases hall (Subgroup.zpowers u) with hb | ht
    · have h1 : u = 1 := Subgroup.zpowers_eq_bot.mp hb
      rw [h1,orderOf_one] at hu
      omega
    · have htop : orderOf u = Nat.card A :=
        orderOf_eq_card_of_forall_mem_zpowers (fun v => by rw [ht]; exact Subgroup.mem_top v)
      rw [hu,hcard] at htop
      exact htop

section SubgroupCriterion
variable (n : ℕ) [NeZero n]
noncomputable local instance : Group (G n) := orbitGroup n

set_option maxHeartbeats 800000 in
theorem X8_prime_subgroups (hn : 2 ≤ n) :
    n.Prime ↔ ∀ S : Subgroup (G n), S = ⊥ ∨ S = ⊤ := by
  have hcard : Nat.card (G n) = n :=
    (Nat.card_congr (powerFinEquiv _ n
      (MPH_exact_order n (NeZero.pos n))).symm).trans
      (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])
  let g : G n := powerAt (MPH_modP (MPH_N n)) 1
  have hg : orderOf g = n := by
    rw [← orderOf_submonoid]
    change orderOf (MPH_modP (MPH_N n)^1) = n
    rw [pow_one,MPH_exact_order n (NeZero.pos n)]
  exact prime_subgroups_of_generator n hn g hcard hg

end SubgroupCriterion

#print axioms X7_order_address
#print axioms X7_pell_primitive
#print axioms X7_unique_nonprimitive_address
#print axioms primitiveAddressEquiv
#print axioms X8_prime_subgroups

end TASAAppendixX
