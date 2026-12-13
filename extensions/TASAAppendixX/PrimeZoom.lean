import TASAAppendixX.TemporalDuality
import Mathlib.Data.Nat.Totient

namespace TASAAppendixX
open TASA

-- The zero address is included: the modulus-one raster has one retained node.
theorem pell_survives_iff (M a : ℕ) (hM : 0 < M) :
    Nat.gcd (MPH_N a) (MPH_N M) = 2 ↔ Nat.Coprime M a := by
  by_cases ha : a = 0
  · subst a
    rw [show MPH_N 0 = 0 by decide, Nat.gcd_zero_left, ← N_one,
      X3_eq_iff M 1 hM (by decide)]
    simp [Nat.Coprime]
  · rw [X3_gcd_iff a M (Nat.pos_of_ne_zero ha) hM]
    change Nat.gcd a M = 1 ↔ Nat.gcd M a = 1
    rw [Nat.gcd_comm a M]

def occupancy (M a : ℕ) : ℕ := if Nat.Coprime M a then 1 else 0

def pellOccupancy (M a : ℕ) : ℕ :=
  if Nat.gcd (MPH_N a) (MPH_N M) = 2 then 1 else 0

theorem X7_occupancy_bridge (M a : ℕ) (hM : 0 < M) :
    pellOccupancy M a = occupancy M a := by
  simp only [pellOccupancy, occupancy, pell_survives_iff M a hM]

def retained (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun a => Nat.gcd (MPH_N a) (MPH_N M) = 2)

theorem X7_retained_count (M : ℕ) (hM : 0 < M) :
    (retained M).card = M.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [retained, Finset.mem_filter, pell_survives_iff M a hM]

theorem X7_count_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    (retained (M*p)).card = (p-1)*(retained M).card := by
  rw [X7_retained_count _ (Nat.mul_pos hM hp.pos), X7_retained_count M hM,
    Nat.totient_mul hc, Nat.totient_prime hp, mul_comm]

def removedBranch (M p a : ℕ) : ℕ :=
  if p ∣ a then occupancy M (a/p) else 0

-- Pointwise conservation: a retained node is either retained again or removed.
theorem X7_split_conservation (M p a : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    occupancy (M*p) a + removedBranch M p a = occupancy M a := by
  by_cases hd : p ∣ a
  · obtain ⟨k,rfl⟩ := hd
    have hno : ¬ Nat.Coprime p (p*k) :=
      fun h => (hp.coprime_iff_not_dvd.mp h) (dvd_mul_right p k)
    have hiff : Nat.Coprime M (p*k) ↔ Nat.Coprime M k := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun h => ⟨hc,h⟩⟩
    simp [occupancy, removedBranch, Nat.coprime_mul_iff_left, hno,
      hiff, Nat.mul_div_cancel_left k hp.pos]
  · have hpa : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hd
    have he : Nat.Coprime (M*p) a ↔ Nat.Coprime M a := by
      exact Nat.coprime_mul_iff_left.trans ⟨And.left,fun h => ⟨h,hpa⟩⟩
    unfold occupancy removedBranch
    rw [if_neg hd,add_zero]
    by_cases hm : Nat.Coprime M a
    · rw [if_pos hm,if_pos (he.mpr hm)]
    · rw [if_neg hm,if_neg (fun h => hm (he.mp h))]

theorem X7_split (M p a : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    occupancy (M*p) a = occupancy M a - removedBranch M p a := by
  have h := X7_split_conservation M p a hp hc
  omega

theorem X7_pell_split (M p a : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    pellOccupancy (M*p) a =
      pellOccupancy M a - (if p ∣ a then pellOccupancy M (a/p) else 0) := by
  simp only [X7_occupancy_bridge _ _ (Nat.mul_pos hM hp.pos),
    X7_occupancy_bridge M _ hM]
  exact X7_split M p a hp hc

-- Exact one removed lift in each retained address fiber.
theorem X7_unique_removed_lift (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) (r : Fin M) :
    ∃! k : Fin (M*p), k.val % M = r.val ∧ p ∣ k.val := by
  let k := Nat.chineseRemainder hc r.val 0
  have hk := k.property
  have hka : k.val % M = r.val := by
    have hh : k.val % M = r.val % M := hk.1
    exact hh.trans (Nat.mod_eq_of_lt r.isLt)
  have hkp : p ∣ k.val := Nat.modEq_zero_iff_dvd.mp hk.2
  have hkl := Nat.chineseRemainder_lt_mul hc r.val 0 hM.ne' hp.ne_zero
  refine ⟨⟨k.val,hkl⟩,⟨hka,hkp⟩,?_⟩
  intro j hj
  apply Fin.ext
  have hja : j.val ≡ k.val [MOD M] := by
    change j.val%M=k.val%M
    exact hj.1.trans hka.symm
  have hjb : j.val ≡ k.val [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr hj.2).trans hk.2.symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hja,hjb⟩
  change j.val%(M*p)=k.val%(M*p) at h
  rwa [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt hkl] at h

-- X.8: a prime period has no proper nontrivial return divisor.
theorem X8_prime_return (n : ℕ) (hn : 2≤n) :
    n.Prime ↔ ∀ d : ℕ, 2≤d → MPH_N d ∣ MPH_N n → d=n := by
  constructor
  · intro hp d hd h
    exact (Nat.dvd_prime_two_le hp hd).mp
      ((X3_dvd_iff d n (by omega)).mp h)
  · intro h
    apply Nat.prime_def_lt'.mpr
    refine ⟨hn, ?_⟩
    intro d hd hlt hdvd
    exact (ne_of_lt hlt) (h d hd (GC_N_dvd d n hdvd))

-- X.9: choose the least new Pell-admissible address, without a prime list.
theorem nextAddress_exists (M : ℕ) (hM : 0<M) :
    ∃ a : ℕ, 2≤a ∧ Nat.gcd (MPH_N a) (MPH_N M)=2 := by
  refine ⟨M+1,by omega, (pell_survives_iff M (M+1) hM).mpr ?_⟩
  have h : Nat.Coprime M (M*1+1) :=
    (Nat.coprime_mul_left_add_right M 1 1).mpr (by simp)
  rw [mul_one] at h
  exact h

noncomputable def nextAddress (M : ℕ) (hM : 0<M) : ℕ :=
  Nat.find (nextAddress_exists M hM)

theorem X9_next_spec (M : ℕ) (hM : 0<M) :
    2≤nextAddress M hM ∧
      Nat.gcd (MPH_N (nextAddress M hM)) (MPH_N M)=2 :=
  Nat.find_spec (nextAddress_exists M hM)

theorem X9_next_minimal (M : ℕ) (hM : 0<M) (a : ℕ)
    (ha : 2≤a) (hc : Nat.Coprime M a) : nextAddress M hM ≤ a :=
  Nat.find_min' (nextAddress_exists M hM)
    ⟨ha,(pell_survives_iff M a hM).mpr hc⟩

theorem X9_next_coprime (M : ℕ) (hM : 0<M) :
    Nat.Coprime M (nextAddress M hM) :=
  (pell_survives_iff M _ hM).mp (X9_next_spec M hM).2

theorem X9_next_prime (M : ℕ) (hM : 0<M) : (nextAddress M hM).Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨(X9_next_spec M hM).1,?_⟩
  intro d hd hlt hdvd
  have hc : Nat.Coprime M d := (X9_next_coprime M hM).of_dvd_right hdvd
  exact (not_le_of_gt hlt) (X9_next_minimal M hM d hd hc)

theorem X9_no_skip (M : ℕ) (hM : 0<M) (q : ℕ) (hq : q.Prime)
    (hlt : q<nextAddress M hM) : q ∣ M := by
  by_contra hn
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
  exact (not_le_of_gt hlt) (X9_next_minimal M hM q hq.two_le hc)

theorem X9_next_new (M : ℕ) (hM : 0<M) : ¬ nextAddress M hM ∣ M :=
  (X9_next_prime M hM).coprime_iff_not_dvd.mp (X9_next_coprime M hM).symm

-- Recursion from the single modulus M=1; each step preserves positivity.
noncomputable def nextLevel (s : {M : ℕ // 0<M}) : {M : ℕ // 0<M} :=
  ⟨s.val * nextAddress s.val s.property,
    Nat.mul_pos s.property (X9_next_prime s.val s.property).pos⟩

noncomputable def zoomLevel : ℕ → {M : ℕ // 0<M}
  | 0 => ⟨1,by decide⟩
  | k+1 => nextLevel (zoomLevel k)

noncomputable def zoomPrime (k : ℕ) : ℕ :=
  nextAddress (zoomLevel k).val (zoomLevel k).property

theorem X9_zoom_prime (k : ℕ) : (zoomPrime k).Prime :=
  X9_next_prime _ _

theorem X9_zoom_mul (k : ℕ) :
    (zoomLevel (k+1)).val = (zoomLevel k).val * zoomPrime k := rfl

theorem X9_zoom_increasing (k : ℕ) : zoomPrime k < zoomPrime (k+1) := by
  by_contra hn
  have hle : zoomPrime (k+1) ≤ zoomPrime k := Nat.le_of_not_gt hn
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hd : zoomPrime (k+1) ∣ (zoomLevel k).val :=
      X9_no_skip _ _ _ (X9_zoom_prime (k+1)) hlt
    have hd' : zoomPrime (k+1) ∣ (zoomLevel (k+1)).val := by
      rw [X9_zoom_mul]
      exact dvd_mul_of_dvd_left hd _
    exact X9_next_new _ _ hd'
  · have hd : zoomPrime (k+1) ∣ (zoomLevel (k+1)).val := by
      rw [X9_zoom_mul,heq]
      exact dvd_mul_left _ _
    exact X9_next_new _ _ hd

-- Completeness and history of the generated sequence.
theorem X9_zoom_strict : StrictMono zoomPrime :=
  strictMono_nat_of_lt_succ X9_zoom_increasing

theorem X9_zoom_lower (k : ℕ) : k+2 ≤ zoomPrime k := by
  induction k with
  | zero => exact (X9_zoom_prime 0).two_le
  | succ k ih =>
    have h := X9_zoom_increasing k
    omega

theorem X9_level_prime_factors (q : ℕ) (hq : q.Prime) (k : ℕ) :
    q ∣ (zoomLevel k).val ↔ ∃ j < k, zoomPrime j = q := by
  induction k with
  | zero =>
    change q ∣ 1 ↔ ∃ j < 0, zoomPrime j = q
    simp [hq.not_dvd_one]
  | succ k ih =>
    rw [X9_zoom_mul,hq.dvd_mul,ih,Nat.prime_dvd_prime_iff_eq hq (X9_zoom_prime k)]
    constructor
    · rintro (⟨j,hj,he⟩ | he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨k,by omega,he.symm⟩
    · rintro ⟨j,hj,he⟩
      by_cases hjk : j<k
      · exact Or.inl ⟨j,hjk,he⟩
      · have hj' : j=k := by omega
        exact Or.inr (hj' ▸ he).symm

theorem X9_all_primes (q : ℕ) (hq : q.Prime) :
    ∃ k : ℕ, zoomPrime k = q := by
  have h : q<zoomPrime q := by
    have hh := X9_zoom_lower q
    omega
  have hd : q ∣ (zoomLevel q).val :=
    X9_no_skip _ _ q hq h
  obtain ⟨j,_,hj⟩ := (X9_level_prime_factors q hq q).mp hd
  exact ⟨j,hj⟩

theorem X9_first_removed_branch (a : ℕ) (ha : 2≤a) :
    ∃ k : ℕ, zoomPrime k = a.minFac ∧
      removedBranch (zoomLevel k).val (zoomPrime k) a = 1 ∧
      ∀ j < k, removedBranch (zoomLevel j).val (zoomPrime j) a = 0 := by
  have hp := Nat.minFac_prime (by omega : a≠1)
  obtain ⟨k,hk⟩ := X9_all_primes a.minFac hp
  have hc : Nat.Coprime (zoomLevel k).val a := by
    by_contra hn
    obtain ⟨q,hq,hqM,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨j,hj,hjq⟩ := (X9_level_prime_factors q hq k).mp hqM
    have hlt := X9_zoom_strict hj
    rw [hjq,hk] at hlt
    exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd hq.two_le hqa)
  have hd : zoomPrime k ∣ a := by rw [hk]; exact Nat.minFac_dvd a
  have hdiv : a / zoomPrime k ∣ a := Nat.div_dvd_of_dvd hd
  have hco := hc.of_dvd_right hdiv
  refine ⟨k,hk,?_,?_⟩
  · simp only [removedBranch,if_pos hd,occupancy,if_pos hco]
  · intro j hj
    have hlt := X9_zoom_strict hj
    rw [hk] at hlt
    have hn : ¬ zoomPrime j ∣ a := by
      intro hd'
      exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd (X9_zoom_prime j).two_le hd')
    simp only [removedBranch,if_neg hn]

-- X.15: no fixed finite address period can decide primality.
theorem X15_collision (L : ℕ) (hL : 0<L) :
    ∃ p c : ℕ, p.Prime ∧ ¬c.Prime ∧ p ≡ c [MOD L] := by
  refine ⟨2,2*(L+1),Nat.prime_two,?_,?_⟩
  · intro hp
    have h : 2 ∣ 2*(L+1) := dvd_mul_right _ _
    have he := (Nat.dvd_prime_two_le hp (by decide : 2≤(2:ℕ))).mp h
    omega
  · apply (Nat.modEq_iff_dvd' (by omega : 2≤2*(L+1))).mpr
    exact ⟨2,by omega⟩

theorem X15_no_fixed_period (L : ℕ) (hL : 0<L) (f : Fin L → Prop)
    (h : ∀ a : ℕ, a.Prime ↔ f ⟨a%L,Nat.mod_lt a hL⟩) : False := by
  obtain ⟨p,c,hp,hc,he⟩ := X15_collision L hL
  have hf : (⟨p%L,Nat.mod_lt p hL⟩ : Fin L) = ⟨c%L,Nat.mod_lt c hL⟩ :=
    Fin.ext he
  apply hc
  apply (h c).mpr
  rw [← hf]
  exact (h p).mp hp

-- Same two addresses in all matrix registers having a common period L.
theorem X15_matrix_collision (m L : ℕ) (h : MPH_modP m ^ L = 1) :
    MPH_modP m ^ 2 = MPH_modP m ^ (2*(L+1)) := by
  rw [show 2*(L+1)=2+L*2 by omega,pow_add,pow_mul,h,one_pow,mul_one]

#print axioms pell_survives_iff
#print axioms X7_count_zoom
#print axioms X7_pell_split
#print axioms X7_unique_removed_lift
#print axioms X8_prime_return
#print axioms X9_next_prime
#print axioms X9_zoom_increasing
#print axioms X9_all_primes
#print axioms X9_first_removed_branch
#print axioms X15_no_fixed_period
#print axioms X15_matrix_collision

end TASAAppendixX
