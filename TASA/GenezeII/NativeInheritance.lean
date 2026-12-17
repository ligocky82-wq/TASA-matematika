import TASA.GenezeII.Spectrum
import TASA.GenezeII.Polarization
import Mathlib

/-! Native phase and polarity transport, independent of analytic realization. -/
namespace TASA.GenezeII.Inheritance
open TASA.GenezeII
open TASA.GenezeII.Spectrum

-- G.21: the phase index is transported, not merely its sign.
def phaseIndex (j : ℕ) : ℕ := j%4

theorem phase_transport (m j : ℕ) :
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 := by
  exact Nat.mul_mod m j 4

theorem phase_table (m j : ℕ) :
    (m%4=0 → phaseIndex (m*j)=0) ∧
    (m%4=1 → phaseIndex (m*j)=phaseIndex j) ∧
    (m%4=2 → phaseIndex (m*j)=(2*phaseIndex j)%4) ∧
    (m%4=3 → phaseIndex (m*j)=(3*phaseIndex j)%4) := by
  unfold phaseIndex
  rw [Nat.mul_mod m j 4]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [h]

theorem polarity_transport (m j : ℕ) :
    Polarization.norm (m*j)=(Polarization.norm j)^m := by
  rw [Polarization.norm,Phase.norm_coordinates,Polarization.norm,Phase.norm_coordinates,
    mul_comm m j,pow_mul]

theorem A_absorbs (m j : ℕ) (hj : j%2=0) : (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hj,mul_zero,Nat.zero_mod]

theorem B_to_A_even (m j : ℕ) (hm : m%2=0) :
    (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hm,zero_mul,Nat.zero_mod]

theorem B_stays_B_odd (m j : ℕ) (hm : m%2=1) (hj : j%2=1) :
    (m*j)%2=1 := by
  rw [Nat.mul_mod m j 2,hm,hj]

theorem A0_absorbs (m j : ℕ) (hj : phaseIndex j=0) :
    phaseIndex (m*j)=0 := by
  rw [phase_transport,hj,mul_zero,Nat.zero_mod]

theorem address_transport (k j m : ℕ) (hj : j < 4*k) (hm : 0 < m) :
    sameAddress k j (m*k) (m*j) ∧ m*j < 4*(m*k) :=
  ⟨sameAddress_scale k j m,address_scale_in_range k j m hj hm⟩

theorem address_norm (j : ℕ) :
    Polarization.norm j=(-1:ℤ)^j := Phase.norm_coordinates j

theorem address_count (k : ℕ) : Nat.card (Fin (4*k))=4*k := by simp

end TASA.GenezeII.Inheritance

#print axioms TASA.GenezeII.Inheritance.phase_transport
#print axioms TASA.GenezeII.Inheritance.phase_table
#print axioms TASA.GenezeII.Inheritance.polarity_transport
#print axioms TASA.GenezeII.Inheritance.A_absorbs
#print axioms TASA.GenezeII.Inheritance.B_to_A_even
#print axioms TASA.GenezeII.Inheritance.B_stays_B_odd
#print axioms TASA.GenezeII.Inheritance.A0_absorbs
#print axioms TASA.GenezeII.Inheritance.address_transport
#print axioms TASA.GenezeII.Inheritance.address_norm
#print axioms TASA.GenezeII.Inheritance.address_count
