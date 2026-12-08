import TASAAppendixX.ArithmeticClosure
import TASAAppendixX.PeriodicTransfer
import Mathlib.Data.Nat.ModEq

namespace TASAAppendixX
open scoped BigOperators

def radicalModulus (M : ℕ) : ℕ := primeSupportProduct M.primeFactors

theorem radical_support (M : ℕ) :
    0 < radicalModulus M ∧ (radicalModulus M).primeFactors=M.primeFactors :=
  primeSupportProduct_pos_support _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem radical_word (M : ℕ) (hM : 0 < M) :
    positiveWord M=positiveWord (radicalModulus M) := by
  obtain ⟨hr,hs⟩ := radical_support M
  funext n
  unfold positiveWord occupancy
  simp only [coprime_of_equal_support M (radicalModulus M) hM hr hs.symm n]

-- Each member of a finite prime support must divide a period.
theorem support_product_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d : ℕ) (hd : ∀ p ∈ S, p ∣ d) : primeSupportProduct S ∣ d := by
  induction S using Finset.induction_on with
  | empty => simp [primeSupportProduct]
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hsupp⟩ := primeSupportProduct_pos_support S hsub
    have hnd : ¬ p ∣ primeSupportProduct S := by
      intro h
      have hh := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,h⟩
      rw [hsupp] at hh
      exact hpS hh
    have hc := hp.coprime_iff_not_dvd.mpr hnd
    have hd' := ih hsub (fun q hq => hd q (Finset.mem_insert_of_mem hq))
    simpa [primeSupportProduct,Finset.prod_insert hpS] using
      hc.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self _ _)) hd'

def WordPeriod (M d : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → positiveWord M (d+n)=positiveWord M n

-- CRT supplies an admitted address n with p dividing d+n whenever p does not divide d.
theorem period_prime_dvd (M d p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hpM : p ∣ M) (hper : WordPeriod M d) : p ∣ d := by
  by_contra hnd
  let S := M.primeFactors.erase p
  let R := primeSupportProduct S
  have hS : ∀ q ∈ S, q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  obtain ⟨hR,hs⟩ := primeSupportProduct_pos_support S hS
  have hnR : ¬ p ∣ R := by
    intro hd
    have hm : p ∈ R.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hR.ne').mpr ⟨hp,hd⟩
    change p ∈ (primeSupportProduct S).primeFactors at hm
    rw [hs] at hm
    exact Finset.not_mem_erase p _ hm
  have hc : Nat.Coprime p R := hp.coprime_iff_not_dvd.mpr hnR
  let r := p-d%p
  have hrpos : 0<r := by
    have := Nat.mod_lt d hp.pos
    dsimp [r]
    omega
  have hrlt : r<p := by
    have hm : d%p≠0 := by
      intro he
      exact hnd (Nat.dvd_of_mod_eq_zero he)
    dsimp [r]
    omega
  have hrd : p ∣ d+r := by
    have he : d+r=p*(d/p+1) := by
      have hh := Nat.mod_add_div d p
      have hm := Nat.mod_lt d hp.pos
      dsimp [r]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [he]
    exact dvd_mul_right _ _
  let c := Nat.chineseRemainder hc r 1
  let n := c.val+p*R
  have hn : 0<n := by
    dsimp [n]
    have hpos : 0 < p*R := Nat.mul_pos hp.pos hR
    omega
  have hnp : n ≡ r [MOD p] := by
    have hzero : p*R ≡ 0 [MOD p] := (dvd_mul_right p R).modEq_zero_nat
    simpa [n] using c.property.1.add hzero
  have hnR' : n ≡ 1 [MOD R] := by
    have hzero : p*R ≡ 0 [MOD R] := (dvd_mul_left R p).modEq_zero_nat
    simpa [n] using c.property.2.add hzero
  have hadmit : Nat.Coprime M n := by
    apply Classical.byContradiction
    intro hbad
    obtain ⟨q,hq,hqm,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    by_cases hqp : q=p
    · subst q
      have hdr := (hnp.dvd_iff (dvd_refl p)).mp hqn
      exact (not_le_of_gt hrlt) (Nat.le_of_dvd hrpos hdr)
    · have hmem : q ∈ S := Finset.mem_erase.mpr
        ⟨hqp,(Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hq,hqm⟩⟩
      have hqR : q ∣ R := by
        apply Nat.dvd_of_mem_primeFactors
        change q ∈ (primeSupportProduct S).primeFactors
        rw [hs]
        exact hmem
      exact hq.not_dvd_one ((hnR'.dvd_iff hqR).mp hqn)
  have hpd : p ∣ d+n :=
    ((hnp.add_left d).dvd_iff (dvd_refl p)).mpr hrd
  have hnot : ¬Nat.Coprime M (d+n) :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpM,hpd⟩
  have he := hper n hn
  have hleft : positiveWord M (d+n) = 0 := by
    unfold positiveWord occupancy
    rw [if_neg (by omega : d+n ≠ 0),if_neg hnot]
    rfl
  have hright : positiveWord M n = 1 := by
    unfold positiveWord occupancy
    rw [if_neg hn.ne',if_pos hadmit]
    rfl
  rw [hleft,hright] at he
  exact zero_ne_one he

theorem X13_period_iff (M d : ℕ) (hM : 0<M) :
    WordPeriod M d ↔ radicalModulus M ∣ d := by
  constructor
  · intro h
    apply support_product_dvd _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    intro p hp
    exact period_prime_dvd M d p hM (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) h
  · rintro ⟨k,rfl⟩
    intro n hn
    rw [radical_word M hM]
    exact positiveWord_blocks _ (radical_support M).1 _ _ hn

theorem X13_minimum_period (M : ℕ) (hM : 0<M) :
    0<radicalModulus M ∧ WordPeriod M (radicalModulus M) ∧
      ∀ d : ℕ, 0<d → WordPeriod M d → radicalModulus M≤d := by
  refine ⟨(radical_support M).1,(X13_period_iff M _ hM).mpr (dvd_refl _),?_⟩
  intro d hd hper
  exact Nat.le_of_dvd hd ((X13_period_iff M d hM).mp hper)

-- The left shift is a coefficient operator, including the zero-constant correction.
def shiftWord (w : ℕ → ℤ) (n : ℕ) : ℤ := if n=0 then 0 else w (n+1)

noncomputable def shiftSeries (F : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (shiftWord (decodeWord F))

theorem X13_shift_read (F : PowerSeries ℤ) (n : ℕ) (hn : 0<n) :
    decodeWord (shiftSeries F) n=decodeWord F (n+1) := by
  rw [shiftSeries,X13_inverse,shiftWord,if_neg hn.ne']

theorem X13_shift_identity (F : PowerSeries ℤ) (hF : decodeWord F 0=0) :
    (PowerSeries.X : PowerSeries ℤ)*shiftSeries F =
      F-PowerSeries.C ℤ (decodeWord F 1)*PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [mul_comm (PowerSeries.X : PowerSeries ℤ),← pow_one (PowerSeries.X : PowerSeries ℤ),PowerSeries.coeff_mul_X_pow']
  rw [map_sub]
  rw [PowerSeries.coeff_mul_X_pow']
  change (if 1≤n then decodeWord (shiftSeries F) (n-1) else 0)=
    decodeWord F n-(if 1≤n then PowerSeries.coeff ℤ (n-1) (PowerSeries.C ℤ (decodeWord F 1)) else 0)
  rw [shiftSeries,X13_inverse]
  by_cases hn : n=0
  · subst n
    simp [hF]
  · by_cases h1 : n=1
    · subst n
      simp [shiftWord]
    · have hgt : 1<n := by omega
      have hc : PowerSeries.coeff ℤ (n-1) (PowerSeries.C ℤ (decodeWord F 1)) = 0 := by
        rw [PowerSeries.coeff_C,if_neg (by omega)]
      rw [if_pos (show 1≤n by omega),if_pos (show 1≤n by omega),hc,sub_zero,
        shiftWord,if_neg (by omega),show n-1+1=n by omega]

-- The finite numerator and positive periodic word determine each other.
theorem X13_block_degree (m : ℕ) (w : ℕ → ℤ) :
    Polynomial.natDegree (weightedNumerator m w) ≤ m := by
  unfold weightedNumerator
  exact Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

theorem X13_block_zero (m : ℕ) (w : ℕ → ℤ) :
    (weightedNumerator m w).coeff 0=0 := by
  simp [weightedNumerator,PowerSeries.coeff_trunc,encodeWord,weightedWord]

theorem X13_block_roundtrip (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    weightedWord m (Polynomial.coeff (weightedNumerator m w)) = weightedWord m w := by
  funext n
  by_cases hn : n=0
  · simp [hn,weightedWord]
  · have hr : 0<(n-1)%m+1 := by omega
    have hle : (n - 1) % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ hm)
    change (if n=0 then 0 else (weightedNumerator m w).coeff ((n-1)%m+1)) =
      (if n=0 then 0 else w ((n-1)%m+1))
    have hlt : (n - 1) % m + 1 < m + 1 := Nat.lt_succ_of_le hle
    rw [if_neg hn,if_neg hn,weightedNumerator,PowerSeries.coeff_trunc,if_pos hlt]
    simp only [encodeWord,PowerSeries.coeff_mk]
    exact weightedWord_first m w _ hr hle

-- The prime prefix is an exact polynomial, not a numerical approximation.
def primePrefixWord (h n : ℕ) : ℤ := if n.Prime ∧ n≤h then 1 else 0

def primeWord (n : ℕ) : ℤ := if n.Prime then 1 else 0

theorem X14_prime_prefix_coeff (M h X n : ℕ) (_hh : 1≤h) (_hX : h≤X)
    (hb : X<(h+1)^2) (horizon : Horizon M h) (hn : n≤X) :
    primeWord n=positiveWord M n-(if n=1 then 1 else 0)+primePrefixWord h n := by
  by_cases hz : n=0
  · subst n
    simp [primeWord,positiveWord,primePrefixWord]
  · have hs := X12_survivor M h n horizon (Nat.pos_of_ne_zero hz) (lt_of_le_of_lt hn hb)
    unfold primeWord positiveWord primePrefixWord occupancy
    simp only [if_neg hz,hs]
    by_cases h1 : n=1
    · subst n
      simp [Nat.not_prime_one]
    · by_cases hp : n.Prime
      · by_cases hle : n≤h
        · simp [h1,hp,hle,show ¬h<n by omega]
        · simp [h1,hp,hle,show h<n by omega]
      · simp [h1,hp]

noncomputable def primePrefixPolynomial (X : ℕ) : Polynomial ℤ :=
  PowerSeries.trunc (X+1) (encodeWord primeWord)

theorem X14_prime_prefix (M h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) (horizon : Horizon M h) :
    primePrefixPolynomial X =
      PowerSeries.trunc (X+1) (rasterSeries M)-Polynomial.X+
      PowerSeries.trunc (X+1) (encodeWord (primePrefixWord h)) := by
  apply Polynomial.ext
  intro n
  simp only [primePrefixPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
    PowerSeries.coeff_trunc,rasterSeries,encodeWord,PowerSeries.coeff_mk,Polynomial.coeff_X]
  by_cases hn : n<X+1
  · simp only [if_pos hn]
    rw [X14_prime_prefix_coeff M h X n hh hX hb horizon (by omega)]
    by_cases h : n=1 <;> simp [h,eq_comm]
  · have hne : n≠1 := by omega
    simp [hn,hne,Ne.symm hne]

#print axioms X13_period_iff
#print axioms X13_minimum_period
#print axioms X13_shift_read
#print axioms X13_shift_identity
#print axioms X13_block_degree
#print axioms X13_block_roundtrip
#print axioms X14_prime_prefix

end TASAAppendixX
