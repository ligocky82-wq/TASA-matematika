import TASA.GenezeII.Unified
import TASA.AppendixYFinal
import Mathlib

/-! Native residual identities, moved before the analytic comparison. -/
namespace TASA.GenezeII.NativeResidual
open TASA.GenezeII.PrimePattern
open TASA.GenezeII.Unified
open TASA.AppendixY

-- Exact native residual is a recoverable record of the occupancy,
-- not a stochastic error term.
theorem residue_native_read (m n : ℕ) :
    Reference.residue m (n+1)-Reference.residue m n+Reference.capacity m =
      (m:ℤ)*BridgeX.rootBit (n+1) m := by
  rw [BridgeX.rootBit_eq]
  exact Reference.residue_recover_bit m n

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem residue_determines_birth (k n : ℕ) (hk : 0 < k) (hn : n+1 < 4*k) :
    Reference.residue k (n+1)-Reference.residue k n+Reference.capacity k = (k:ℤ)
      ↔ n+1 ∈ births k := by
  rw [residue_native_read]
  have hkZ : (k:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have he : BridgeX.rootBit (n+1) k=BridgeX.rootBit k (n+1) := by
    unfold BridgeX.rootBit
    rw [Nat.gcd_comm]
  rw [he,← native_birth_bit k (n+1) hk hn]
  constructor
  · intro h
    have hh : (k:ℤ)*(BridgeX.rootBit k (n+1)-1)=0 := by linear_combination h
    have hzero := (mul_eq_zero.mp hh).resolve_left hkZ
    omega
  · intro h
    rw [h,mul_one]

theorem residue_generation (j X : ℕ) :
    Reference.residue (Final.modulus (j+1)) X =
      (Final.generator j : ℤ) *
        (Reference.residue (Final.modulus j) X -
         Reference.residue (Final.modulus j) (X/Final.generator j)) +
      Reference.capacity (Final.modulus j) * ((X%Final.generator j : ℕ) : ℤ) :=
  Final.native_residue_transport j X

theorem residue_bound_exact (m X : ℕ) (hm : 0 < m) :
    |Reference.residue m X| ≤ Reference.capacity m*((m:ℤ)-Reference.capacity m) :=
  Reference.residue_bound m X hm

end TASA.GenezeII.NativeResidual

#print axioms TASA.GenezeII.NativeResidual.residue_native_read
#print axioms TASA.GenezeII.NativeResidual.residue_determines_birth
#print axioms TASA.GenezeII.NativeResidual.residue_generation
#print axioms TASA.GenezeII.NativeResidual.residue_bound_exact
