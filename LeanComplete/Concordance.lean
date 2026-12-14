import TASA
import TASAAppendixX

namespace TASA.LeanComplete
open TASA

noncomputable section

-- LC1: the two independently defined Pell readouts have the same bit.
theorem pell_bit_agrees (m a : ℕ) :
    (TASAAppendixX.pellOccupancy m a : ℤ) = AppendixY.Y_bit a m := by
  unfold TASAAppendixX.pellOccupancy AppendixY.Y_bit
  split <;> simp_all

-- LC2: the next generator is uniquely determined by the least missing prime.
theorem next_generator_agrees (m : ℕ) (hm : 0 < m) :
    TASAAppendixX.nextAddress m hm = AppendixY.BridgeX.nextGenerator m hm := by
  have hy := AppendixY.BridgeX.X9_next_least_missing_prime m hm
  apply le_antisymm
  · by_contra hn
    exact hy.2.1 (TASAAppendixX.X9_no_skip m hm _ hy.1 (lt_of_not_ge hn))
  · exact hy.2.2 _ (TASAAppendixX.X9_next_prime m hm)
      (TASAAppendixX.X9_next_new m hm)

-- LC3: equality of the next generators follows from equality of states.
theorem generator_agrees_of_state (j : ℕ)
    (h : TASAAppendixX.zoomLevel j = AppendixY.Final.state j) :
    TASAAppendixX.zoomPrime j = AppendixY.Final.generator j := by
  unfold TASAAppendixX.zoomPrime AppendixY.Final.generator
  calc
    TASAAppendixX.nextAddress (TASAAppendixX.zoomLevel j).val
        (TASAAppendixX.zoomLevel j).property =
      AppendixY.BridgeX.nextGenerator (TASAAppendixX.zoomLevel j).val
        (TASAAppendixX.zoomLevel j).property := next_generator_agrees _ _
    _ = AppendixY.BridgeX.nextGenerator (AppendixY.Final.state j).val
        (AppendixY.Final.state j).property :=
      congrArg (fun s : {m : ℕ // 0 < m} => AppendixY.BridgeX.nextGenerator s.val s.property) h

-- LC4: induction establishes identity of every layer, not a finite test.
theorem state_agrees (j : ℕ) :
    TASAAppendixX.zoomLevel j = AppendixY.Final.state j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Subtype.ext
    change (TASAAppendixX.zoomLevel (j+1)).val = AppendixY.Final.modulus (j+1)
    rw [TASAAppendixX.X9_zoom_mul, AppendixY.Final.modulus_step]
    exact congrArg₂ (· * ·) (congrArg Subtype.val ih) (generator_agrees_of_state j ih)

theorem modulus_agrees (j : ℕ) :
    (TASAAppendixX.zoomLevel j).val = AppendixY.Final.modulus j :=
  congrArg Subtype.val (state_agrees j)

theorem generator_agrees (j : ℕ) :
    TASAAppendixX.zoomPrime j = AppendixY.Final.generator j :=
  generator_agrees_of_state j (state_agrees j)

-- LC5: the newest genealogical address agrees with the X layer.
theorem genealogy_address_agrees (j : ℕ) :
    TASA.Geneze.address (TASA.Geneze.chainSet j) =
      (TASAAppendixX.zoomLevel j).val :=
  (TASA.Geneze.chainSet_address j).trans (modulus_agrees j).symm

-- LC6: Z prediction and the corrected G readout agree below the X horizon.
theorem prediction_agrees (j a : ℕ)
    (h : a < TASAAppendixX.zoomPrime j * TASAAppendixX.zoomPrime j) :
    AppendixZ.prediction j a = TASA.Geneze.correctedPair j a := by
  rw [TASA.Geneze.corrected_pair_exact]
  apply AppendixZ.horizon_exact
  simpa only [generator_agrees j] using h

end
end TASA.LeanComplete

#print axioms TASA.LeanComplete.pell_bit_agrees
#print axioms TASA.LeanComplete.next_generator_agrees
#print axioms TASA.LeanComplete.state_agrees
#print axioms TASA.LeanComplete.modulus_agrees
#print axioms TASA.LeanComplete.generator_agrees
#print axioms TASA.LeanComplete.genealogy_address_agrees
#print axioms TASA.LeanComplete.prediction_agrees
#print axioms TASA.LeanComplete.generator_agrees_of_state
