import TASA.AppendixYFinal
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

open scoped BigOperators

namespace TASA.AppendixZ
open TASA.AppendixY

noncomputable section

-- Z.1: transport on the certified native chain.
theorem capacity_step (j : ℕ) :
    Reference.capacity (Final.modulus (j+1)) =
      ((Final.generator j : ℤ)-1)*Reference.capacity (Final.modulus j) := by
  rw [Final.modulus_step]
  exact Reference.capacity_zoom _ _ (Final.generator_prime j) (Final.generator_coprime j)

theorem earlier_prime_present (j a : ℕ) (ha : Nat.Prime a)
    (hlt : a < Final.generator j) : a ∣ Final.modulus j := by
  by_contra hn
  have hh := Final.generator_least j a ha hn
  omega

theorem later_prime_coprime (j a : ℕ) (ha : Nat.Prime a)
    (hle : Final.generator j ≤ a) : Nat.Coprime a (Final.modulus j) := by
  apply ha.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨k,hk,he⟩ := Final.prime_divisor_origin a j ha hd
  have hh := Final.generator_strict hk
  omega

-- The corrected prediction retains already-generated primes and removes 0,1.
def prediction (j a : ℕ) : ℤ :=
  if a < Final.generator j then Y_primeBit a else Y_bit a (Final.modulus j)

theorem prediction_nonneg (j a : ℕ) : 0 ≤ prediction j a := by
  unfold prediction
  split
  · rw [Y_primeBit_correct]
    split <;> omega
  · exact (Y_bit_bounds a (Final.modulus j)).1

theorem prediction_prime (j a : ℕ) (ha : Nat.Prime a) : prediction j a = 1 := by
  unfold prediction
  split
  · simp [Y_primeBit_correct, ha]
  · exact Reference.bit_of_coprime a _ ha.pos
      (later_prime_coprime j a ha (by omega))

-- Z.8: exact finite horizon for the actual generated layer.
theorem horizon_bit_exact (j a : ℕ) (ha : Final.generator j ≤ a)
    (hh : a < Final.generator j * Final.generator j) :
    Y_bit a (Final.modulus j) = if Nat.Prime a then 1 else 0 := by
  have hg := (Final.generator_prime j).one_lt
  by_cases hp : Nat.Prime a
  · rw [if_pos hp]
    exact Reference.bit_of_coprime a _ hp.pos (later_prime_coprime j a hp ha)
  · rw [if_neg hp]
    apply Reference.bit_of_not_coprime a _ (by omega)
    intro hc
    have hprime := Nat.minFac_prime (by omega : a ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a) hp
    have hlt : a.minFac < Final.generator j := by
      by_contra hn
      have hle : Final.generator j ≤ a.minFac := by omega
      have hm : Final.generator j * Final.generator j ≤ a.minFac * a.minFac :=
        Nat.mul_le_mul hle hle
      simp only [pow_two] at hs
      omega
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨a.minFac,hprime,Nat.minFac_dvd a,earlier_prime_present j a.minFac hprime hlt⟩) hc

theorem horizon_exact (j a : ℕ)
    (hh : a < Final.generator j * Final.generator j) :
    prediction j a = if Nat.Prime a then 1 else 0 := by
  unfold prediction
  split
  · exact Y_primeBit_correct a
  · exact horizon_bit_exact j a (by omega) hh

-- The first failure is not an estimate: the next generator's square survives.
theorem first_failure (j : ℕ) :
    prediction j (Final.generator j * Final.generator j) = 1 ∧
      ¬ Nat.Prime (Final.generator j * Final.generator j) := by
  let q := Final.generator j
  have hp : Nat.Prime q := Final.generator_prime j
  have hc : Nat.Coprime q (Final.modulus j) := Final.generator_coprime j
  have hq : q < q*q := by
    have h := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    simpa using h
  have hc2 : Nat.Coprime (q*q) (Final.modulus j) :=
    ((Zoom.coprime_product (Final.modulus j) q q).mpr ⟨hc.symm,hc.symm⟩).symm
  change prediction j (q*q) = 1 ∧ ¬ Nat.Prime (q*q)
  constructor
  · unfold prediction
    have hnot : ¬ q*q < Final.generator j := by
      change ¬ q*q < q
      omega
    rw [if_neg hnot]
    exact Reference.bit_of_coprime _ _ (Nat.mul_pos hp.pos hp.pos) hc2
  · intro hn
    rcases (Nat.dvd_prime hn).mp (dvd_mul_left q q) with h | h <;>
      have hh := hp.one_lt <;> omega

def CompleteThrough (j X : ℕ) : Prop :=
  ∀ a ≤ X, prediction j a = if Nat.Prime a then 1 else 0

-- Z.9: necessary and sufficient depth, not merely a sufficient estimate.
theorem complete_iff (j X : ℕ) :
    CompleteThrough j X ↔ X < Final.generator j * Final.generator j := by
  constructor
  · intro h
    by_contra hn
    have hbad := first_failure j
    have he := h (Final.generator j * Final.generator j) (by omega)
    rw [hbad.1, if_neg hbad.2] at he
    omega
  · intro h a ha
    exact horizon_exact j a (lt_of_le_of_lt ha h)

theorem minimal_horizon_layer (h X : ℕ) (hlo : h*h ≤ X)
    (hhi : X < (h+1)*(h+1)) :
    CompleteThrough (Final.horizonLayer h) X ∧
      ∀ j < Final.horizonLayer h, ¬ CompleteThrough j X := by
  constructor
  · apply (complete_iff _ _).mpr
    have hn := Final.cutoff_next h
    have hh : h+1 ≤ Final.generator (Final.horizonLayer h) := by omega
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul hh hh)
  · intro j hj hc
    have hp := Final.cutoff_previous h j hj
    have hh := (complete_iff j X).mp hc
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul hp hp) hlo)) hh

-- Z.7: no false negatives and monotonic corrected prediction.
theorem raw_monotone (j a : ℕ) (ha : 0 < a) :
    Y_bit a (Final.modulus (j+1)) ≤ Y_bit a (Final.modulus j) := by
  rw [Final.modulus_step, Zoom.bit_split a _ _ ha
    (Final.generator_prime j) (Final.generator_coprime j)]
  split
  · have hh := (Y_bit_bounds (a/Final.generator j) (Final.modulus j)).1
    omega
  · omega

theorem prediction_monotone (j a : ℕ) : prediction (j+1) a ≤ prediction j a := by
  by_cases h : a < Final.generator (j+1)
  · have he : prediction (j+1) a = Y_primeBit a := by
      unfold prediction
      rw [if_pos h]
    rw [he, Y_primeBit_correct]
    by_cases hp : Nat.Prime a
    · rw [if_pos hp, prediction_prime j a hp]
    · rw [if_neg hp]
      exact prediction_nonneg j a
  · have hh := Final.generator_growth j
    have hn : ¬ a < Final.generator j := by omega
    have hg := (Final.generator_prime j).one_lt
    unfold prediction
    rw [if_neg h, if_neg hn]
    exact raw_monotone j a (by omega)

def windowCount (j A L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, prediction j (A+i)

def primeWindow (A L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, if Nat.Prime (A+i) then 1 else 0

theorem window_monotone (j A L : ℕ) :
    windowCount (j+1) A L ≤ windowCount j A L := by
  unfold windowCount
  exact Finset.sum_le_sum fun i _ => prediction_monotone j (A+i)

theorem window_exact (j A L : ℕ)
    (h : A+L ≤ Final.generator j * Final.generator j) :
    windowCount j A L = primeWindow A L := by
  unfold windowCount primeWindow
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  exact horizon_exact j (A+i) (by omega)

-- Z.10/11: local count and residual transport in integer form.
theorem interval_zoom (m p A B : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    Y_count (m*p) B - Y_count (m*p) A =
      Y_count m B - Y_count m A - (Y_count m (B/p)-Y_count m (A/p)) := by
  rw [Zoom.count_split m p B hp hc, Zoom.count_split m p A hp hc]
  ring

theorem interval_residue (m A B : ℕ) :
    (m : ℤ)*(Y_count m B-Y_count m A) =
      Reference.capacity m*((B : ℤ)-(A : ℤ)) +
        Reference.residue m B-Reference.residue m A :=
  Reference.interval_balance m A B

-- Z.2/3/12: exact CRT lift of an arbitrary allowed finite phase set.
-- The old set can encode any collection of earlier prime restrictions.
def liftSet {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) : Finset (ZMod (m*k)) :=
  (s.product t).map (ZMod.chineseRemainder h).symm.toEquiv.toEmbedding

theorem lift_card {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) :
    (liftSet h s t).card = s.card*t.card := by
  simp [liftSet]

theorem lift_mem {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod (m*k)) :
    x ∈ liftSet h s t ↔
      (ZMod.chineseRemainder h x).1 ∈ s ∧ (ZMod.chineseRemainder h x).2 ∈ t := by
  unfold liftSet
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    change (ZMod.chineseRemainder h).symm y = x at he
    have he' : (ZMod.chineseRemainder h) x = y := by
      rw [← he]
      exact (ZMod.chineseRemainder h).apply_symm_apply y
    rw [he']
    exact Finset.mem_product.mp hy
  · intro hx
    apply Finset.mem_map.mpr
    refine ⟨ZMod.chineseRemainder h x,Finset.mem_product.mpr hx,?_⟩
    exact (ZMod.chineseRemainder h).symm_apply_apply x

def allowed {p : ℕ} [NeZero p] (H : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ \ H

theorem allowed_card {p : ℕ} [NeZero p] (H : Finset (ZMod p)) :
    (allowed H).card = p-H.card := by
  rw [allowed, Finset.card_sdiff (Finset.subset_univ H)]
  simp

theorem geometry_zoom {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (forbidden : Finset (ZMod p)) :
    (liftSet h s (allowed forbidden)).card = s.card*(p-forbidden.card) := by
  rw [lift_card, allowed_card]

-- Fiber of a fixed old phase; no averaging approximation.
theorem fiber_card {m k : ℕ} (h : Nat.Coprime m k)
    (x : ZMod m) (t : Finset (ZMod k)) :
    (liftSet h ({x} : Finset (ZMod m)) t).card = t.card := by
  rw [lift_card]
  simp

-- Z.4: shared scaling cancels in cross-multiplied normalization.
theorem shared_scale (a b c d k : ℤ) (ha : c=k*a) (hb : d=k*b) :
    c*b = d*a := by
  rw [ha,hb]
  ring

-- Z.5/6: finite-difference law for the exact multi-zoom factor.
def zoomFactor : List ℤ → ℤ → ℤ
  | [], _ => 1
  | p::ps, r => (p-r)*zoomFactor ps r

def deltaN : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f => f
  | n+1, f => fun x => deltaN n f (x+1)-deltaN n f x

theorem delta_succ (n : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    deltaN (n+1) f x = deltaN n f (x+1)-deltaN n f x := rfl

theorem delta_linear (n : ℕ) (p : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    deltaN (n+1) (fun r => (p-r)*f r) x =
      (p-x)*deltaN (n+1) f x - ((n : ℤ)+1)*deltaN n f (x+1) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.zero_eq, Nat.zero_add, deltaN, Nat.cast_zero]
    ring
  | succ n ih =>
    rw [delta_succ (n+1), ih, ih]
    rw [delta_succ (n+1) f x, delta_succ n f (x+1)]
    push_cast
    ring

theorem top_difference (ps : List ℤ) (x : ℤ) :
    deltaN ps.length (zoomFactor ps) x =
      (-1 : ℤ)^ps.length * (ps.length.factorial : ℤ) := by
  induction ps generalizing x with
  | nil => simp [zoomFactor, deltaN]
  | cons p ps ih =>
    have hz : deltaN (ps.length+1) (zoomFactor ps) x = 0 := by
      rw [delta_succ, ih, ih]
      ring
    change deltaN (ps.length+1) (fun r => (p-r)*zoomFactor ps r) x =
      (-1 : ℤ)^(ps.length+1) * ((ps.length+1).factorial : ℤ)
    rw [delta_linear, hz, ih]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem next_difference_zero (ps : List ℤ) (x : ℤ) :
    deltaN (ps.length+1) (zoomFactor ps) x = 0 := by
  rw [delta_succ, top_difference, top_difference]
  ring

-- Explicit offset phases: the forbidden phases are the negatives of the
-- translated coordinates, not an arbitrary fitted collection.
def forbiddenOffsets {p : ℕ} (H : Finset ℤ) : Finset (ZMod p) :=
  H.image (fun h : ℤ => -(h : ZMod p))

theorem offset_allowed_iff {p : ℕ} [NeZero p] (H : Finset ℤ) (x : ZMod p) :
    x ∈ allowed (forbiddenOffsets H) ↔
      ∀ h ∈ H, x + (h : ZMod p) ≠ 0 := by
  simp only [allowed, forbiddenOffsets, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · intro hn h hh he
    apply hn
    refine ⟨h,hh,?_⟩
    calc
      -(h : ZMod p) = (x+(h : ZMod p))-(h : ZMod p) := by rw [he, zero_sub]
      _ = x := by abel
  · intro hall he
    obtain ⟨h,hh,hx⟩ := he
    apply hall h hh
    rw [← hx]
    simp

theorem offset_geometry {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (H : Finset ℤ) :
    (liftSet h s (allowed (forbiddenOffsets H))).card =
      s.card*(p-(forbiddenOffsets (p:=p) H).card) :=
  geometry_zoom h s (forbiddenOffsets H)

-- The actual fiber is empty over a forbidden parent phase and has exactly
-- the cardinality of the new allowed set over every allowed parent phase.
def phaseFiber {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m) :
    Finset (ZMod (m*k)) :=
  if x ∈ s then liftSet h ({x} : Finset (ZMod m)) t else ∅

theorem phase_fiber_mem {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m)
    (y : ZMod (m*k)) :
    y ∈ phaseFiber h s t x ↔
      y ∈ liftSet h s t ∧ (ZMod.chineseRemainder h y).1 = x := by
  by_cases hx : x ∈ s
  · rw [phaseFiber, if_pos hx, lift_mem, lift_mem]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨he,ht⟩
      refine ⟨⟨?_,ht⟩,he⟩
      rw [he]
      exact hx
    · rintro ⟨⟨_,ht⟩,he⟩
      exact ⟨he,ht⟩
  · rw [phaseFiber, if_neg hx, lift_mem]
    constructor
    · intro hy
      simp at hy
    · rintro ⟨⟨hs,_⟩,he⟩
      exfalso
      apply hx
      rwa [he] at hs

theorem phase_fiber_card {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m) :
    (phaseFiber h s t x).card = if x ∈ s then t.card else 0 := by
  by_cases hx : x ∈ s <;> simp [phaseFiber,hx,fiber_card]

-- Integer form of the exact density ratio D_{j+1}/D_j=(p-1)/p.
theorem density_cross (j : ℕ) :
    (Final.generator j : ℤ)*(Final.modulus j : ℤ)*
      Reference.capacity (Final.modulus (j+1)) =
    ((Final.generator j : ℤ)-1)*(Final.modulus (j+1) : ℤ)*
      Reference.capacity (Final.modulus j) := by
  rw [capacity_step, Final.modulus_step, Nat.cast_mul]
  ring

-- Iteration of a common single-step geometric order.
theorem multi_zoom_chain (a : ℕ → ℤ) (p : ℕ → ℤ) (r : ℤ)
    (hs : ∀ i, a (i+1) = (p i-r)*a i) (j k : ℕ) :
    a (j+k) = a j * ∏ i ∈ Finset.range k, (p (j+i)-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, hs, ih, Finset.prod_range_succ]
    ring

#print axioms complete_iff
#print axioms minimal_horizon_layer
#print axioms prediction_monotone
#print axioms window_exact
#print axioms geometry_zoom
#print axioms fiber_card
#print axioms top_difference
#print axioms offset_allowed_iff
#print axioms phase_fiber_mem
#print axioms phase_fiber_card
#print axioms multi_zoom_chain

end
end TASA.AppendixZ
