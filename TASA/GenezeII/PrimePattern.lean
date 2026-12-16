import TASA.GenezeII.Inheritance
import Mathlib

/-! G.22–G.23: primitive birth, prime capacity and phase asymmetry.
All counts refer to first occurrences in the native binomial spectrum. -/
namespace TASA.GenezeII.PrimePattern
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance

def births (k : ℕ) : Finset ℕ :=
  (Finset.range (4*k)).filter (fun j => Nat.Coprime k j)

theorem mem_births (k j : ℕ) :
    j ∈ births k ↔ j < 4*k ∧ Nat.Coprime k j := by
  simp [births]

theorem birth_is_first_root (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    j ∈ births k ↔
    ∀ h l : ℕ, 0 < h → h < k → l < 4*h → root k j ≠ root h l := by
  rw [mem_births,and_iff_right hj,← fresh_iff_coprime k j hk hj]
  unfold fresh
  constructor
  · intro hf h l hh hlt hl he
    exact hf h l hh hlt hl ((root_address_iff k j h l hk hh hj hl).mp he)
  · intro hf h l hh hlt hl he
    exact hf h l hh hlt hl ((root_address_iff k j h l hk hh hj hl).mpr he)

theorem birth_card (k : ℕ) (hk : 0 < k) : (births k).card=4*k.totient := by
  rw [← fresh_sectors_card]
  symm
  apply Finset.card_bij (fun x _ => x.2+k*x.1)
  · rintro ⟨r,a⟩ hx
    simp only [freshSectors,Finset.mem_product,Finset.mem_range,Finset.mem_filter] at hx
    exact (mem_births _ _).mpr ⟨sector_address_range k r a hx.1 hx.2.1,
      (Nat.coprime_add_mul_left_right k a r).mpr hx.2.2⟩
  · rintro ⟨r,a⟩ hx ⟨s,b⟩ hy he
    simp only [freshSectors,Finset.mem_product,Finset.mem_range,Finset.mem_filter] at hx hy
    obtain ⟨hr,ha⟩ := sector_unique k r s a b hk hx.2.1 hy.2.1 he
    exact Prod.ext hr ha
  · intro j hj
    obtain ⟨hj,hc⟩ := (mem_births k j).mp hj
    obtain ⟨r,a,hr,ha,he⟩ := sector_decomposition k j hk hj
    have hc' : Nat.Coprime k a := by
      apply (Nat.coprime_add_mul_left_right k a r).mp
      rw [← he]
      exact hc
    refine ⟨(r,a),?_,he.symm⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc'⟩⟩

theorem prime_maximum (k : ℕ) (hk : 0 < k) :
    (births k).card=4*(k-1) ↔ Nat.Prime k := by
  rw [birth_card k hk,← fresh_sectors_card]
  exact prime_maximal_birth k hk

theorem birth_capacity_bound (k : ℕ) (hk : 1 < k) :
    (births k).card≤4*(k-1) := by
  rw [birth_card k (by omega)]
  have ht := Nat.totient_lt (n:=k) (by omega)
  omega

def phaseBirths (k r : ℕ) : Finset ℕ :=
  (births k).filter (fun j => j%4=r)

theorem mem_phaseBirths (k r j : ℕ) :
    j ∈ phaseBirths k r ↔ j < 4*k ∧ Nat.Coprime k j ∧ j%4=r := by
  simp [phaseBirths,mem_births,and_assoc]

-- For an odd k the four lifts of each reduced residue visit each phase once.
private theorem odd_residue_table :
    ∀ a b r : Fin 4, b.val%2=1 →
      ∃! t : Fin 4, (a.val+b.val*t.val)%4=r.val := by
  intro a b r hb
  fin_cases a <;> fin_cases b <;> fin_cases r
  all_goals norm_num at hb
  all_goals first
    | refine ⟨(0:Fin 4),by decide,?_⟩
    | refine ⟨(1:Fin 4),by decide,?_⟩
    | refine ⟨(2:Fin 4),by decide,?_⟩
    | refine ⟨(3:Fin 4),by decide,?_⟩
  all_goals intro t ht
  all_goals fin_cases t <;> norm_num at ht ⊢
  all_goals decide

theorem odd_sector_unique (k a r : ℕ) (hk : k%2=1) (hr : r < 4) :
    ∃! t : ℕ, t < 4 ∧ (a+k*t)%4=r := by
  let aa : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  let bb : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
  let rr : Fin 4 := ⟨r,hr⟩
  have hb : bb.val%2=1 := by
    change (k%4)%2=1
    omega
  obtain ⟨t,ht,hu⟩ := odd_residue_table aa bb rr hb
  have hred (s : ℕ) (hs : s < 4) :
      (a+k*s)%4=(aa.val+bb.val*s)%4 := by
    change (a+k*s)%4=(a%4+(k%4)*s)%4
    calc
      _ = (a%4+((k%4)*(s%4))%4)%4 := by
        rw [Nat.add_mod a (k*s) 4,Nat.mul_mod k s 4]
      _ = _ := by
        rw [Nat.mod_eq_of_lt hs]
        omega
  refine ⟨t.val,⟨t.isLt,?_⟩,?_⟩
  · rw [hred t.val t.isLt]
    exact ht
  · intro s hs
    have he : (aa.val+bb.val*(⟨s,hs.1⟩ : Fin 4).val)%4=rr.val := by
      exact (hred s hs.1).symm.trans hs.2
    exact congrArg Fin.val (hu ⟨s,hs.1⟩ he)

theorem odd_phase_card (k r : ℕ) (hk : k%2=1) (hr : r < 4) :
    (phaseBirths k r).card=k.totient := by
  have hp : 0 < k := by omega
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_bij (fun j _ => j%k)
  · intro j hj
    obtain ⟨hj,hc,_⟩ := (mem_phaseBirths k r j).mp hj
    have he := Nat.mod_add_div j k
    have hc' : Nat.Coprime k (j%k) := by
      apply (Nat.coprime_add_mul_left_right k (j%k) (j/k)).mp
      rw [he]
      exact hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hp),hc'⟩
  · intro j hj l hl he
    obtain ⟨hj,_,hjr⟩ := (mem_phaseBirths k r j).mp hj
    obtain ⟨hl,_,hlr⟩ := (mem_phaseBirths k r l).mp hl
    have hjq : j/k < 4 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hj)
    have hlq : l/k < 4 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hl)
    obtain ⟨t,_,hu⟩ := odd_sector_unique k (j%k) r hk hr
    have h1 : (j%k+k*(j/k))%4=r := by rw [Nat.mod_add_div]; exact hjr
    have h2 : (j%k+k*(l/k))%4=r := by rw [he,Nat.mod_add_div]; exact hlr
    have hq : j/k=l/k := (hu (j/k) ⟨hjq,h1⟩).trans (hu (l/k) ⟨hlq,h2⟩).symm
    calc
      j = j%k+k*(j/k) := (Nat.mod_add_div j k).symm
      _ = l%k+k*(l/k) := by rw [he,hq]
      _ = l := Nat.mod_add_div l k
  · intro a ha
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp ha
    have ha' := Finset.mem_range.mp ha
    obtain ⟨t,ht,_⟩ := odd_sector_unique k a r hk hr
    refine ⟨a+k*t,(mem_phaseBirths k r _).mpr
      ⟨sector_address_range k t a ht.1 ha',
        (Nat.coprime_add_mul_left_right k a t).mpr hc,ht.2⟩,?_⟩
    simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt ha']

theorem even_birth_is_odd (k j : ℕ) (hk : k%2=0) (hj : j ∈ births k) : j%2=1 := by
  have hc := ((mem_births k j).mp hj).2
  by_contra hn
  have h0 : 2 ∣ k := ⟨k/2,by omega⟩
  have h1 : 2 ∣ j := ⟨j/2,by omega⟩
  have hd := Nat.dvd_gcd h0 h1
  rw [hc.gcd_eq_one] at hd
  norm_num at hd

theorem even_phase_zero (k r : ℕ) (hk : k%2=0) (hr : r%2=0) :
    phaseBirths k r=∅ := by
  ext j
  constructor
  · intro hj
    have h := (mem_phaseBirths k r j).mp hj
    have ho := even_birth_is_odd k j hk ((mem_births k j).mpr ⟨h.1,h.2.1⟩)
    exfalso
    omega
  · intro hj
    simp at hj

-- Reflection exchanges phases 1 and 3 while preserving primitivity.
theorem reflection_coprime (k j : ℕ) (hj : j≤4*k) (hc : Nat.Coprime k j) :
    Nat.Coprime k (4*k-j) := by
  have hk := Nat.gcd_dvd_left k (4*k-j)
  have hl := Nat.gcd_dvd_right k (4*k-j)
  have hm : Nat.gcd k (4*k-j) ∣ 4*k := dvd_trans hk (dvd_mul_left k 4)
  have hs : Nat.gcd k (4*k-j) ∣ j := by
    have h := Nat.dvd_sub hm hl
    have he : 4*k-(4*k-j)=j := by omega
    rwa [he] at h
  have hd := Nat.dvd_gcd hk hs
  rw [hc.gcd_eq_one] at hd
  exact Nat.dvd_one.mp hd

theorem reflected_phase_card (k : ℕ) :
    (phaseBirths k 1).card=(phaseBirths k 3).card := by
  apply Finset.card_bij (fun j _ => 4*k-j)
  · intro j hj
    obtain ⟨h0,hc,hr⟩ := (mem_phaseBirths k 1 j).mp hj
    exact (mem_phaseBirths k 3 _).mpr
      ⟨by omega,reflection_coprime k j (by omega) hc,by omega⟩
  · intro j hj l hl he
    have h0 := ((mem_phaseBirths k 1 j).mp hj).1
    have h1 := ((mem_phaseBirths k 1 l).mp hl).1
    omega
  · intro j hj
    obtain ⟨h0,hc,hr⟩ := (mem_phaseBirths k 3 j).mp hj
    exact ⟨4*k-j,(mem_phaseBirths k 1 _).mpr
      ⟨by omega,reflection_coprime k j (by omega) hc,by omega⟩,by omega⟩

theorem even_phase_partition (k : ℕ) (hk : k%2=0) :
    births k=phaseBirths k 1 ∪ phaseBirths k 3 := by
  ext j
  simp only [Finset.mem_union,mem_phaseBirths,mem_births]
  constructor
  · intro h
    have ho := even_birth_is_odd k j hk ((mem_births k j).mpr h)
    have hc : j%4=1 ∨ j%4=3 := by omega
    rcases hc with h1 | h3
    · exact Or.inl ⟨h.1,h.2,h1⟩
    · exact Or.inr ⟨h.1,h.2,h3⟩
  · rintro (h | h) <;> exact ⟨h.1,h.2.1⟩

theorem phase_1_3_disjoint (k : ℕ) :
    Disjoint (phaseBirths k 1) (phaseBirths k 3) := by
  apply Finset.disjoint_left.mpr
  intro j h1 h3
  have h := ((mem_phaseBirths k 1 j).mp h1).2.2
  have g := ((mem_phaseBirths k 3 j).mp h3).2.2
  omega

theorem even_phase_card (k : ℕ) (hk : 0 < k) (he : k%2=0) :
    (phaseBirths k 0).card=0 ∧ (phaseBirths k 2).card=0 ∧
    (phaseBirths k 1).card=2*k.totient ∧ (phaseBirths k 3).card=2*k.totient := by
  have h := birth_card k hk
  rw [even_phase_partition k he,Finset.card_union_of_disjoint (phase_1_3_disjoint k)] at h
  have heq := reflected_phase_card k
  refine ⟨by rw [even_phase_zero k 0 he (by decide)]; simp,
    by rw [even_phase_zero k 2 he (by decide)]; simp,by omega,by omega⟩

theorem odd_prime_phase_card (k r : ℕ) (hp : Nat.Prime k) (ho : k%2=1) (hr : r < 4) :
    (phaseBirths k r).card=k-1 := by
  rw [odd_phase_card k r ho hr,Nat.totient_prime hp]

-- Finite cumulative law: the excess of each B phase over each A
-- phase is exactly twice the sum of totients over even layers.
def oddMass (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, if (k+1)%2=1 then (k+1).totient else 0
def evenMass (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, if (k+1)%2=0 then (k+1).totient else 0
def phaseMass (H r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, (phaseBirths (k+1) r).card

theorem phase_mass_A (H r : ℕ) (hr : r < 4) (he : r%2=0) :
    phaseMass H r=oddMass H := by
  unfold phaseMass oddMass
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k+1)%2=1
  · rw [odd_phase_card _ _ hk hr,if_pos hk]
  · have h0 : (k+1)%2=0 := by omega
    rw [even_phase_zero _ _ h0 he,if_neg hk]
    rfl

theorem phase_mass_B (H r : ℕ) (hr : r < 4) (ho : r%2=1) :
    phaseMass H r=oddMass H+2*evenMass H := by
  unfold phaseMass oddMass evenMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k+1)%2=1
  · have h0 : ¬ (k+1)%2=0 := by omega
    rw [odd_phase_card _ _ hk hr,if_pos hk,if_neg h0]
    simp
  · have h0 : (k+1)%2=0 := by omega
    have ht := even_phase_card (k+1) (by omega) h0
    have hh : r=1 ∨ r=3 := by omega
    rcases hh with rfl | rfl
    · rw [ht.2.2.1,if_neg hk,if_pos h0]
      simp
    · rw [ht.2.2.2,if_neg hk,if_pos h0]
      simp

theorem finite_asymmetry (H : ℕ) :
    phaseMass H 1=phaseMass H 0+2*evenMass H ∧
    phaseMass H 3=phaseMass H 2+2*evenMass H := by
  rw [phase_mass_B H 1 (by decide) (by decide),
    phase_mass_B H 3 (by decide) (by decide),
    phase_mass_A H 0 (by decide) (by decide),
    phase_mass_A H 2 (by decide) (by decide)]
  exact ⟨rfl,rfl⟩

end TASA.GenezeII.PrimePattern

#print axioms TASA.GenezeII.PrimePattern.mem_births
#print axioms TASA.GenezeII.PrimePattern.birth_is_first_root
#print axioms TASA.GenezeII.PrimePattern.birth_card
#print axioms TASA.GenezeII.PrimePattern.prime_maximum
#print axioms TASA.GenezeII.PrimePattern.birth_capacity_bound
#print axioms TASA.GenezeII.PrimePattern.mem_phaseBirths
#print axioms TASA.GenezeII.PrimePattern.odd_sector_unique
#print axioms TASA.GenezeII.PrimePattern.odd_phase_card
#print axioms TASA.GenezeII.PrimePattern.even_birth_is_odd
#print axioms TASA.GenezeII.PrimePattern.even_phase_zero
#print axioms TASA.GenezeII.PrimePattern.reflection_coprime
#print axioms TASA.GenezeII.PrimePattern.reflected_phase_card
#print axioms TASA.GenezeII.PrimePattern.even_phase_partition
#print axioms TASA.GenezeII.PrimePattern.phase_1_3_disjoint
#print axioms TASA.GenezeII.PrimePattern.even_phase_card
#print axioms TASA.GenezeII.PrimePattern.odd_prime_phase_card
#print axioms TASA.GenezeII.PrimePattern.phase_mass_A
#print axioms TASA.GenezeII.PrimePattern.phase_mass_B
#print axioms TASA.GenezeII.PrimePattern.finite_asymmetry
