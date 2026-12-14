import LeanComplete.Concordance

open scoped BigOperators

namespace TASA.LeanComplete

noncomputable section

-- LC7: equality of counts, capacities and densities.
theorem occupancy_agrees (m a : ℕ) (hm : 0 < m) :
    (TASAAppendixX.occupancy m a : ℤ) = AppendixY.Y_bit a m := by
  rw [← TASAAppendixX.X7_occupancy_bridge m a hm]
  exact pell_bit_agrees m a

theorem count_agrees (m x : ℕ) (hm : 0 < m) :
    (TASAAppendixX.countNodes m x : ℤ) = AppendixY.Y_count m x := by
  induction x with
  | zero => simp [TASAAppendixX.countNodes, AppendixY.Y_count]
  | succ x ih =>
    rw [TASAAppendixX.countNodes, Nat.cast_add, ih,
      occupancy_agrees m (x+1) hm, AppendixY.Zoom.count_succ]

theorem capacity_agrees (m : ℕ) (hm : 0 < m) :
    (m.totient : ℤ) = AppendixY.Reference.capacity m := by
  simpa only [TASAAppendixX.countNodes_cycle, AppendixY.Reference.capacity]
    using count_agrees m m hm

theorem genealogy_capacity_agrees (j : ℕ) :
    TASA.Geneze.cap (TASA.Geneze.chainSet j) =
      (TASAAppendixX.zoomLevel j).val.totient := by
  have h := TASA.Geneze.chainSet_cap j
  rw [← modulus_agrees j, ← capacity_agrees _ (TASAAppendixX.zoomLevel j).property] at h
  exact_mod_cast h

theorem genealogy_density_agrees (j : ℕ) :
    TASA.Geneze.density (TASA.Geneze.chainSet j) =
      TASAAppendixX.density (TASAAppendixX.zoomLevel j).val := by
  unfold TASA.Geneze.density TASAAppendixX.density
  rw [genealogy_capacity_agrees j, genealogy_address_agrees j]

-- LC8: identity and conservation of the phase residual.
theorem residue_agrees (m x : ℕ) (hm : 0 < m) :
    TASAAppendixX.residual m x = AppendixY.Reference.residue m x := by
  unfold TASAAppendixX.residual AppendixY.Reference.residue AppendixY.Y_res
  rw [count_agrees m x hm, capacity_agrees m hm]

theorem paired_phase_agrees (m p x : ℕ) (hm : 0 < m)
    (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    TASAAppendixX.residual (m*p) x =
      (p : ℤ)*(TASAAppendixX.residual m x-TASAAppendixX.residual m (x/p))+
        (m.totient : ℤ)*((x%p : ℕ) : ℤ) ∧
    TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m (x/p)-
        (m.totient : ℤ)*((x%p : ℕ) : ℤ) ∧
    TASAAppendixX.residual (m*p) x+TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m x := by
  simp only [residue_agrees (m*p) x (Nat.mul_pos hm hp.pos),
    residue_agrees m x hm, residue_agrees m (x/p) hm, capacity_agrees m hm]
  exact TASA.Geneze.paired_residue m p x hp hc

-- LC9: X reconstructs the formal raster; Z reconstructs its prefix.
theorem raster_prefix_agrees (m x : ℕ) (hm : 0 < m) :
    (∑ a ∈ Finset.range x,
      TASAAppendixX.decodeWord (TASAAppendixX.rasterSeries m) (a+1)) =
      AppendixY.Y_count m x := by
  unfold AppendixY.Y_count
  apply Finset.sum_congr rfl
  intro a _
  rw [TASAAppendixX.X13_raster_read m (a+1) (by omega),
    occupancy_agrees m (a+1) hm]

theorem reconstructed_prefix_agrees (m p x : ℕ) (hm : 0 < m)
    (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    (∑ a ∈ Finset.range x, TASAAppendixX.decodeWord
      (TASAAppendixX.recoverSeries p (TASAAppendixX.rasterSeries (m*p))) (a+1)) =
      AppendixZ.inversePrefix m p x x := by
  rw [TASAAppendixX.X14_raster_inverse m p hp hc.symm, raster_prefix_agrees m x hm]
  exact AppendixZ.inverse_prefix_finite m p x hp hc

-- The audit witness W16 is evaluated on the embedded native Pell state.
def rationalState (v : ℤ × ℤ) : ℚ × ℚ := ((v.1 : ℚ), (v.2 : ℚ))

theorem audit_norm_agrees (v : ℤ × ℤ) :
    W16_Q (rationalState v) = (Q v : ℚ) := by
  simp [W16_Q, rationalState, Q]

theorem audit_tick_agrees (v : ℤ × ℤ) :
    W16_P (rationalState v) = rationalState (T (T v)) := by
  apply Prod.ext <;> simp [W16_P, rationalState, T] <;> ring

theorem audit_full_tick (n : ℕ) :
    W16_Q (rationalState (pellPair n)) = 1 ∧
    W16_L (rationalState (pellPair n))
      (W16_sub (W16_P (rationalState (pellPair n))) (rationalState (pellPair n))) +
      W16_Q (W16_sub (W16_P (rationalState (pellPair n))) (rationalState (pellPair n))) = 0 ∧
    W16_P (rationalState (pellPair n)) = rationalState (pellPair (n+1)) := by
  have hn : W16_Q (rationalState (pellPair n)) = 1 := by
    rw [audit_norm_agrees, ← G_full_tick n, orbit_invariant, pow_mul]
    norm_num
  have hs := TASA.Geneze.pell_signature (rationalState (pellPair n)) hn
  exact ⟨hn, hs.2.1, audit_tick_agrees (pellPair n)⟩

-- LC10: one certificate over every layer and every finite prefix.
theorem complete_composition (j x : ℕ) :
    let m := (TASAAppendixX.zoomLevel j).val
    let p := TASAAppendixX.zoomPrime j
    m = AppendixY.Final.modulus j ∧
    p = AppendixY.Final.generator j ∧
    TASA.Geneze.address (TASA.Geneze.chainSet j) = m ∧
    TASA.Geneze.density (TASA.Geneze.chainSet j) = TASAAppendixX.density m ∧
    (TASAAppendixX.countNodes m x : ℤ) = AppendixY.Y_count m x ∧
    TASAAppendixX.residual (m*p) x + TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m x ∧
    (∑ a ∈ Finset.range x, TASAAppendixX.decodeWord
      (TASAAppendixX.recoverSeries p (TASAAppendixX.rasterSeries (m*p))) (a+1)) =
      AppendixZ.inversePrefix m p x x ∧
    (x < p*p → AppendixZ.prediction j x = TASA.Geneze.correctedPair j x) ∧
    W16_Q (rationalState (pellPair j)) = 1 ∧
    W16_P (rationalState (pellPair j)) = rationalState (pellPair (j+1)) := by
  dsimp only
  have hm := (TASAAppendixX.zoomLevel j).property
  have hp := TASAAppendixX.X9_zoom_prime j
  have hc : Nat.Coprime (TASAAppendixX.zoomPrime j)
      (TASAAppendixX.zoomLevel j).val :=
    (TASAAppendixX.X9_next_coprime _ hm).symm
  have hphase := paired_phase_agrees _ _ x hm hp hc
  have haudit := audit_full_tick j
  exact ⟨modulus_agrees j, generator_agrees j, genealogy_address_agrees j,
    genealogy_density_agrees j, count_agrees _ x hm, hphase.2.2,
    reconstructed_prefix_agrees _ _ x hm hp hc, prediction_agrees j x,
    haudit.1, haudit.2.2⟩

end
end TASA.LeanComplete

#print axioms TASA.LeanComplete.occupancy_agrees
#print axioms TASA.LeanComplete.count_agrees
#print axioms TASA.LeanComplete.capacity_agrees
#print axioms TASA.LeanComplete.genealogy_capacity_agrees
#print axioms TASA.LeanComplete.genealogy_density_agrees
#print axioms TASA.LeanComplete.residue_agrees
#print axioms TASA.LeanComplete.paired_phase_agrees
#print axioms TASA.LeanComplete.raster_prefix_agrees
#print axioms TASA.LeanComplete.reconstructed_prefix_agrees
#print axioms TASA.LeanComplete.audit_norm_agrees
#print axioms TASA.LeanComplete.audit_tick_agrees
#print axioms TASA.LeanComplete.audit_full_tick
#print axioms TASA.LeanComplete.complete_composition
