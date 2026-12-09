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
  history : ∀ X J, (X : ℤ) = Y_count (modulus J) X +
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
  analyticImage : ∀ ps : List ℕ, Operations.validLayers ps →
    ∀ s : ℂ, 1 < s.re → LSeries (Operations.dirCoeff ps.prod) s = Operations.productImage ps s

theorem constructive_audit : Audit := by
  refine ⟨native_output_exact, native_count_exact, generator_complete, generator_strict,
    native_history, Reference.residue_bound, native_square_boundary,
    Carrier.no_scalar_time_decoder, ?_, actual_zero_decoder_obstruction,
    Operations.read_word, Operations.product_image_eq⟩
  intro L hL
  apply Y_periodic_obstruction (fun a : ℕ => a%L) L hL
  intro a
  simp [Nat.add_mod]

#print axioms generator_complete
#print axioms generator_unique
#print axioms native_history
#print axioms native_residue_transport
#print axioms native_count_exact
#print axioms actual_zero_decoder_obstruction
#print axioms constructive_audit

end
end TASA.AppendixY.Final
