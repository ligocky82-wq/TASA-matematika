import TASA.AppendixYOperations

open scoped BigOperators

namespace TASA.AppendixY.Final

noncomputable section

-- The chain starts at the unit register and uses the least native admissible
-- address. No sequence of primes or analytic observations is supplied.
def state : ℕ → {m : ℕ // 0 < m}
  | 0 => ⟨1, by decide⟩
  | j+1 =>
    let m := state j
    let p := BridgeX.nextGenerator m.val m.property
    ⟨m.val*p, Nat.mul_pos m.property (BridgeX.X9_next_prime m.val m.property).pos⟩

def modulus (j : ℕ) : ℕ := (state j).val
def generator (j : ℕ) : ℕ :=
  BridgeX.nextGenerator (state j).val (state j).property

theorem modulus_zero : modulus 0 = 1 := rfl

theorem modulus_pos (j : ℕ) : 0 < modulus j := (state j).property

theorem modulus_step (j : ℕ) : modulus (j+1) = modulus j * generator j := rfl

theorem generator_prime (j : ℕ) : Nat.Prime (generator j) :=
  BridgeX.X9_next_prime (state j).val (state j).property

theorem generator_coprime (j : ℕ) : Nat.Coprime (generator j) (modulus j) :=
  Reference.next_coprime (state j).val (state j).property

theorem generator_least (j q : ℕ) (hq : Nat.Prime q) (hnd : ¬ q ∣ modulus j) :
    generator j ≤ q :=
  (BridgeX.X9_next_least_missing_prime (state j).val (state j).property).2.2 q hq hnd

theorem generator_missing (j : ℕ) : ¬ generator j ∣ modulus j :=
  (BridgeX.X9_next_least_missing_prime (state j).val (state j).property).2.1

theorem generator_growth (j : ℕ) : generator j < generator (j+1) := by
  have hn := generator_missing (j+1)
  have hnd : ¬ generator (j+1) ∣ modulus j := by
    intro hd
    apply hn
    rw [modulus_step]
    exact dvd_trans hd (dvd_mul_right _ _)
  have hle := generator_least j (generator (j+1)) (generator_prime (j+1)) hnd
  have hne : generator j ≠ generator (j+1) := by
    intro he
    apply hn
    rw [modulus_step, ← he]
    exact dvd_mul_left _ _
  omega

theorem generator_strict : StrictMono generator :=
  strictMono_nat_of_lt_succ generator_growth

theorem generator_lower (j : ℕ) : j+2 ≤ generator j := by
  induction j with
  | zero => have h := (generator_prime 0).one_lt; omega
  | succ j ih => have h := generator_growth j; omega

-- X.9 completeness: every prime is contained after finitely many native steps.
theorem prime_eventually_included (q : ℕ) (hq : Nat.Prime q) :
    q ∣ modulus q := by
  by_contra hn
  have hl := generator_least q q hq hn
  have hg := generator_lower q
  omega

theorem prime_divisor_origin (q j : ℕ) (hq : Nat.Prime q)
    (hd : q ∣ modulus j) : ∃ k < j, generator k = q := by
  induction j with
  | zero =>
    rw [modulus_zero] at hd
    have he := Nat.dvd_one.mp hd
    have hh := hq.one_lt
    omega
  | succ j ih =>
    rw [modulus_step] at hd
    rcases (hq.dvd_mul.mp hd) with hd | hd
    · obtain ⟨k,hk,he⟩ := ih hd
      exact ⟨k,by omega,he⟩
    · rcases (Nat.dvd_prime (generator_prime j)).mp hd with he | he
      · have hh := hq.one_lt
        omega
      · exact ⟨j,by omega,he.symm⟩

theorem generator_complete (q : ℕ) :
    Nat.Prime q ↔ ∃ j, generator j = q := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := prime_divisor_origin q q h (prime_eventually_included q h)
    exact ⟨j,hj⟩
  · rintro ⟨j,rfl⟩
    exact generator_prime j

theorem generator_unique (q : ℕ) (hq : Nat.Prime q) :
    ∃! j, generator j = q := by
  obtain ⟨j,hj⟩ := (generator_complete q).mp hq
  exact ⟨j,hj,fun k hk => generator_strict.injective (hk.trans hj.symm)⟩

theorem unit_count (X : ℕ) : Y_count 1 X = (X : ℤ) := by
  induction X with
  | zero => simp [Y_count]
  | succ x ih =>
    rw [Zoom.count_succ, ih, Y_bit_native (x+1) 1 (by omega)]
    simp

theorem native_history (X J : ℕ) :
    (X : ℤ) = Y_count (modulus J) X +
      ∑ j ∈ Finset.range J, Y_count (modulus j) (X/generator j) := by
  have h := Zoom.history_split modulus generator X J modulus_step generator_prime generator_coprime
  simpa only [modulus_zero, unit_count] using h

theorem native_residue_transport (j X : ℕ) :
    Reference.residue (modulus (j+1)) X =
      (generator j : ℤ) *
        (Reference.residue (modulus j) X -
         Reference.residue (modulus j) (X/generator j)) +
      Reference.capacity (modulus j) * ((X%generator j : ℕ) : ℤ) := by
  rw [modulus_step]
  exact Reference.residue_zoom (modulus j) (generator j) X
    (generator_prime j) (generator_coprime j)

-- The retained prime offsets the one-unit loss at its square.
theorem native_square_boundary (j : ℕ) :
    Y_count (modulus (j+1)) (generator j * generator j)+1 =
      Y_count (modulus j) (generator j * generator j-1) := by
  rw [modulus_step]
  exact Reference.square_boundary (state j).val (state j).property

-- Exact native output for every finite horizon. The input is only X.
def nativeCount (X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, BridgeX.rootHorizonBit (Nat.sqrt X) (a+1)

theorem native_count_exact (X : ℕ) : nativeCount X = Y_primeCount X :=
  BridgeX.X12_root_count X

theorem native_output_exact (X : ℕ) :
    Y_spec X (BridgeX.rootHorizonBit (Nat.sqrt X)) :=
  fun a ha => BridgeX.X12_root_exact X a ha

-- Select the first layer whose next generator exceeds the horizon cutoff.
theorem cutoff_exists (h : ℕ) : ∃ j, h < generator j :=
  ⟨h,by have hg := generator_lower h; omega⟩

def horizonLayer (h : ℕ) : ℕ := Nat.find (cutoff_exists h)

theorem cutoff_next (h : ℕ) : h < generator (horizonLayer h) :=
  Nat.find_spec (cutoff_exists h)

theorem cutoff_previous (h k : ℕ) (hk : k < horizonLayer h) :
    generator k ≤ h := by
  by_contra hn
  have he : h < generator k := by omega
  have hmin : horizonLayer h ≤ k := Nat.find_min' (cutoff_exists h) he
  omega

-- The generated layer contains exactly the prime support of the cutoff.
theorem cutoff_prime_support (h q : ℕ) (hq : Nat.Prime q) :
    q ∣ modulus (horizonLayer h) ↔ q ≤ h := by
  constructor
  · intro hd
    obtain ⟨k,hk,he⟩ := prime_divisor_origin q (horizonLayer h) hq hd
    rw [← he]
    exact cutoff_previous h k hk
  · intro hl
    by_contra hn
    have hg := generator_least (horizonLayer h) q hq hn
    have hc := cutoff_next h
    omega

theorem cutoff_coprime (h a : ℕ) :
    Nat.Coprime a (modulus (horizonLayer h)) ↔ Nat.Coprime a h.factorial := by
  constructor
  · intro hc
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hm := (cutoff_prime_support h q hq).mpr (hq.dvd_factorial.mp hd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hm⟩) hc
  · intro hc
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hm := hq.dvd_factorial.mpr ((cutoff_prime_support h q hq).mp hd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hm⟩) hc

theorem cutoff_bit (h a : ℕ) (ha : 0 < a) :
    Y_bit a (modulus (horizonLayer h)) = Y_bit a h.factorial := by
  rw [Y_bit_native a _ ha, Y_bit_native a _ ha]
  change (if Nat.Coprime a (modulus (horizonLayer h)) then (1:ℤ) else 0) =
    (if Nat.Coprime a h.factorial then 1 else 0)
  by_cases hc : Nat.Coprime a (modulus (horizonLayer h))
  · simp only [if_pos hc, if_pos ((cutoff_coprime h a).mp hc)]
  · have hn : ¬ Nat.Coprime a h.factorial := fun h' => hc ((cutoff_coprime h a).mpr h')
    simp only [if_neg hc, if_neg hn]

-- Literal X.12 count from the generated layer, not merely a parallel algorithm.
theorem native_layer_count (h X : ℕ) (hh : 0 < h) (hle : h ≤ X)
    (hhor : X < (h+1)^2) :
    Y_primeCount X = Y_primeCount h - 1 + Y_count (modulus (horizonLayer h)) X := by
  let m := modulus (horizonLayer h)
  have he : h+(X-h)=X := by omega
  have hs : Y_horizonCount h X =
      Y_primeCount h + ∑ a ∈ Finset.range (X-h), Y_bit (h+a+1) m := by
    calc
      Y_horizonCount h X = Y_horizonCount h (h+(X-h)) := congrArg (Y_horizonCount h) he.symm
      _ = _ := by
        unfold Y_horizonCount Y_primeCount
        rw [Finset.sum_range_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ht := Finset.mem_range.mp ha
          simp [Y_horizonBit, show a+1 ≤ h by omega, Y_primeBit_correct]
        · apply Finset.sum_congr rfl
          intro a _
          have ht : h < h+a+1 := by omega
          simp only [Y_horizonBit, if_neg (not_le.mpr ht), if_pos (show 1 < h+a+1 by omega)]
          exact (cutoff_bit h (h+a+1) (by omega)).symm
  have hsplit : Y_count m X = Y_count m h +
      ∑ a ∈ Finset.range (X-h), Y_bit (h+a+1) m := by
    calc
      Y_count m X = Y_count m (h+(X-h)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  have hone : Y_count m h = 1 :=
    Reference.before_generator_count m (modulus_pos (horizonLayer h)) h hh (cutoff_next h)
  rw [Y_count_primes h X hhor] at hs
  change Y_primeCount X = Y_primeCount h - 1 + Y_count m X
  linarith only [hs,hsplit,hone]

-- Not only arbitrary multiplier images: the actual Euler-product extensions
-- of two verified Dirichlet series have the same strip-zero locations.
theorem actual_zero_decoder_obstruction :
    ¬ ∃ d : Set ℂ → ℕ → ℤ,
      ∀ ps : List ℕ, Operations.validLayers ps →
        ∀ a : ℕ, 0 < a →
          d (Spectrum.stripZeros (Operations.productImage ps)) a =
            Y_bit a ps.prod := by
  rintro ⟨d,hd⟩
  have h0 := hd [5,3,2] (by simp only [Operations.validLayers]; decide) 7 (by decide)
  have h1 := hd [7,5,3,2] (by simp only [Operations.validLayers]; decide) 7 (by decide)
  change d (Spectrum.stripZeros (Operations.productImage [5,3,2])) 7 = Y_bit 7 30 at h0
  change d (Spectrum.stripZeros (Operations.productImage [7,5,3,2])) 7 = Y_bit 7 210 at h1
  rw [← Operations.actual_layer_zero_collision.1] at h1
  exact Operations.actual_layer_zero_collision.2 (h0.symm.trans h1)

-- Explicit constructive specification and counterexamples.
-- The conclusion concerns exact prime reconstruction, the native growth laws
-- and specified reduced observations, not the RH asymptotic error predicate.
structure Audit : Prop where
  exactOutput : ∀ X, Y_spec X (BridgeX.rootHorizonBit (Nat.sqrt X))
  exactCount : ∀ X, nativeCount X = Y_primeCount X
  completeGenesis : ∀ q, Nat.Prime q ↔ ∃ j, generator j = q
  orderedGenesis : StrictMono generator
  history : ∀ X J : ℕ, (X : ℤ) = Y_count (modulus J) X +
    ∑ j ∈ Finset.range J, Y_count (modulus j) (X/generator j)
  phaseBound : ∀ m X : ℕ, 0 < m →
    |Reference.residue m X| ≤ Reference.capacity m*((m : ℤ)-Reference.capacity m)
  boundary : ∀ j, Y_count (modulus (j+1)) (generator j * generator j)+1 =
    Y_count (modulus j) (generator j * generator j-1)
  scalarObstruction : ¬ ∃ d : ℤ → ℕ, ∀ n : ℕ, d (Q (orbit n)) = n
  periodicObstruction : ∀ L : ℕ, 0 < L →
    ¬ ∃ d : ℕ → ℤ, ∀ a, d (a%L) = Y_primeBit a
  zeroObstruction : ¬ ∃ d : Set ℂ → ℕ → ℤ,
    ∀ ps : List ℕ, Operations.validLayers ps →
      ∀ a : ℕ, 0 < a →
        d (Spectrum.stripZeros (Operations.productImage ps)) a = Y_bit a ps.prod
  coefficientInverse : ∀ b : ℕ → ℤ, Operations.readWord (Operations.wordSeries b) = b
  actualLayerCount : ∀ h X : ℕ, 0 < h → h ≤ X → X < (h+1)^2 →
    Y_primeCount X = Y_primeCount h - 1 + Y_count (modulus (horizonLayer h)) X
  residueTransfer : ∀ j X : ℕ,
    Reference.residue (modulus (j+1)) X =
      (generator j : ℤ) * (Reference.residue (modulus j) X -
         Reference.residue (modulus j) (X/generator j)) +
      Reference.capacity (modulus j) * ((X%generator j : ℕ) : ℤ)
  analyticImage : ∀ ps : List ℕ, Operations.validLayers ps →
    ∀ s : ℂ, 1 < s.re → LSeries (Operations.dirCoeff ps.prod) s = Operations.productImage ps s

theorem constructive_audit : Audit := by
  refine ⟨native_output_exact, native_count_exact, generator_complete, generator_strict,
    native_history, Reference.residue_bound, native_square_boundary,
    Carrier.no_scalar_time_decoder, ?_, actual_zero_decoder_obstruction,
    Operations.read_word, native_layer_count, native_residue_transport, Operations.product_image_eq⟩
  intro L hL
  apply Y_periodic_obstruction (fun a : ℕ => a%L) L hL
  intro a
  simp [Nat.add_mod]

#print axioms generator_complete
#print axioms generator_unique
#print axioms native_history
#print axioms native_residue_transport
#print axioms native_count_exact
#print axioms native_layer_count
#print axioms cutoff_prime_support
#print axioms actual_zero_decoder_obstruction
#print axioms constructive_audit

end
end TASA.AppendixY.Final
