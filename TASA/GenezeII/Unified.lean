import TASA.GenezeII.PrimePattern
import TASA.AppendixYBridgeX
import Mathlib

/-! G.24–G.25: native occupancy, compatible residue projections
and the joint theorem relating the original arithmetic readout
to first occurrences of the binomial roots. -/
namespace TASA.GenezeII.Unified
open TASA.GenezeII
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance
open TASA.GenezeII.PrimePattern
open TASA.AppendixY

-- No new primality oracle is introduced: rootBit is the frozen Pell readout.
theorem native_primitive_bit (k j : ℕ) (hk : 0 < k) :
    BridgeX.rootBit k j=1 ↔ Nat.Coprime k j := by
  unfold BridgeX.rootBit
  have he := BridgeX.X3_coprime k j hk
  change Nat.gcd (BridgeX.rootN k) (BridgeX.rootN j)=2 ↔ Nat.gcd k j=1 at he
  change (if Nat.gcd (BridgeX.rootN k) (BridgeX.rootN j)=2 then (1:ℤ) else 0)=1 ↔ Nat.gcd k j=1
  by_cases h : Nat.gcd (BridgeX.rootN k) (BridgeX.rootN j)=2
  · simp [h,he.mp h]
  · have hn : Nat.gcd k j≠1 := fun hh => h (he.mpr hh)
    simp [h,hn]

theorem native_birth_bit (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    BridgeX.rootBit k j=1 ↔ j ∈ births k := by
  rw [native_primitive_bit k j hk,mem_births,and_iff_right hj]

theorem native_root_birth (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    BridgeX.rootBit k j=1 ↔
      ∀ h l : ℕ, 0 < h → h < k → l < 4*h → root k j ≠ root h l := by
  rw [native_birth_bit k j hk hj,birth_is_first_root k j hk hj]

-- G.24: each tuple records the depth, phase index and original tick coordinates.
abbrev Reg := ℕ × ℕ × ℤ × ℤ

def register (M k j : ℕ) : Reg :=
  (k%M,j%M,Phase.p j%(M:ℤ),Phase.q j%(M:ℤ))

def project (M : ℕ) (v : Reg) : Reg :=
  (v.1%M,v.2.1%M,v.2.2.1%(M:ℤ),v.2.2.2%(M:ℤ))

theorem register_project20 (k j : ℕ) :
    project 20 (register 60 k j)=register 20 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_project30 (k j : ℕ) :
    project 30 (register 60 k j)=register 30 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_project4 (k j : ℕ) :
    project 4 (register 60 k j)=register 4 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_phase_read (k j : ℕ) :
    (register 4 k j).2.1=phaseIndex j := rfl

theorem natural_crt60 (a b : ℕ) :
    a%60=b%60 ↔ a%20=b%20 ∧ a%30=b%30 := by omega

theorem integer_crt60 (a b : ℤ) :
    a%60=b%60 ↔ a%20=b%20 ∧ a%30=b%30 := by omega

theorem register_joint_exact (k j h l : ℕ) :
    register 60 k j=register 60 h l ↔
      register 20 k j=register 20 h l ∧ register 30 k j=register 30 h l := by
  constructor
  · intro he
    exact ⟨by rw [← register_project20,← register_project20,he],
      by rw [← register_project30,← register_project30,he]⟩
  · rintro ⟨h20,h30⟩
    have a20 := congrArg Prod.fst h20
    have a30 := congrArg Prod.fst h30
    have b20 := congrArg (fun x : Reg => x.2.1) h20
    have b30 := congrArg (fun x : Reg => x.2.1) h30
    have c20 := congrArg (fun x : Reg => x.2.2.1) h20
    have c30 := congrArg (fun x : Reg => x.2.2.1) h30
    have d20 := congrArg (fun x : Reg => x.2.2.2) h20
    have d30 := congrArg (fun x : Reg => x.2.2.2) h30
    change k%20=h%20 at a20
    change k%30=h%30 at a30
    change j%20=l%20 at b20
    change j%30=l%30 at b30
    change Phase.p j%20=Phase.p l%20 at c20
    change Phase.p j%30=Phase.p l%30 at c30
    change Phase.q j%20=Phase.q l%20 at d20
    change Phase.q j%30=Phase.q l%30 at d30
    exact Prod.ext ((natural_crt60 k h).mpr ⟨a20,a30⟩)
      (Prod.ext ((natural_crt60 j l).mpr ⟨b20,b30⟩)
        (Prod.ext ((integer_crt60 (Phase.p j) (Phase.p l)).mpr ⟨c20,c30⟩)
          ((integer_crt60 (Phase.q j) (Phase.q l)).mpr ⟨d20,d30⟩)))

theorem register_transport_addresses (k j m : ℕ) :
    (register 60 (m*k) (m*j)).1=(m%60*(register 60 k j).1)%60 ∧
    (register 60 (m*k) (m*j)).2.1=(m%60*(register 60 k j).2.1)%60 :=
  ⟨Nat.mul_mod m k 60,Nat.mul_mod m j 60⟩

-- The old modulo-30 occupancy can be read from the common carrier.
theorem native_mod30_projection (k : ℕ) :
    BridgeX.rootBit 30 k=BridgeX.rootBit 30 (k%60) := by
  have hk : k%60+30*(2*(k/60))=k := by
    have he := Nat.mod_add_div k 60
    omega
  have hc : Nat.Coprime 30 k ↔ Nat.Coprime 30 (k%60) := by
    calc
      Nat.Coprime 30 k ↔ Nat.Coprime 30 (k%60+30*(2*(k/60))) := by rw [hk]
      _ ↔ Nat.Coprime 30 (k%60) := Nat.coprime_add_mul_left_right 30 (k%60) (2*(k/60))
  unfold BridgeX.rootBit
  have h1 := BridgeX.X3_coprime 30 k (by decide)
  have h2 := BridgeX.X3_coprime 30 (k%60) (by decide)
  change Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN k)=2 ↔ Nat.Coprime 30 k at h1
  change Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN (k%60))=2 ↔ Nat.Coprime 30 (k%60) at h2
  have h := h1.trans (hc.trans h2.symm)
  by_cases he : Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN k)=2
  · simp [he,h.mp he]
  · have hn : Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN (k%60))≠2 :=
      fun hh => he (h.mpr hh)
    simp [he,hn]

theorem native_mod30_read (k : ℕ) :
    BridgeX.rootBit k 30=BridgeX.rootBit 30 (register 60 k 0).1 := by
  calc
    _ = BridgeX.rootBit 30 k := by
      unfold BridgeX.rootBit
      rw [Nat.gcd_comm]
    _ = _ := native_mod30_projection k

-- G.25: exact equivalence between the old horizon output and root birth capacity.
theorem native_prime_capacity (X k : ℕ) (hk : 0 < k) (hX : k≤X) :
    BridgeX.rootHorizonBit (Nat.sqrt X) k=1 ↔ (births k).card=4*(k-1) := by
  rw [BridgeX.X12_root_exact X k hX,prime_maximum k hk]
  by_cases hp : Nat.Prime k <;> simp [hp]

theorem native_primitive_transport (k j m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hj : j < 4*k) :
    root k j=root (m*k) (m*j) ∧
    Polarization.norm (m*j)=(Polarization.norm j)^m ∧
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 :=
  ⟨root_transport k j m hk hm hj,polarity_transport m j,phase_transport m j⟩

-- The old native bit characterizes birth in the actual complex root set,
-- not merely a formal count. Root phase and Pell norm agree exactly.
theorem native_root_norm (k j : ℕ) (hk : 0 < k) :
    w (root k j)^k=(Polarization.norm j:ℂ) := by
  rw [root_signed_power k j hk,Polarization.norm,Phase.norm_coordinates]
  push_cast
  rfl

theorem native_new_root_not_inherited (k j m : ℕ) (hk : 0 < k)
    (hm : 1 < m) (hj : j < 4*k) :
    (m*j) ∉ births (m*k) := by
  intro hb
  have hm0 : 0 < m := by omega
  have hp := Nat.mul_pos hm0 hk
  have hr := address_scale_in_range k j m hj hm0
  have h := (birth_is_first_root (m*k) (m*j) hp hr).mp hb
  have hlt : k < m*k := by
    simpa using Nat.mul_lt_mul_of_pos_right hm hk
  exact h k j hk hlt hj (root_transport k j m hk hm0 hj).symm

theorem unified_generation (X k j m : ℕ) (hk : 0 < k) (hX : k≤X)
    (hj : j < 4*k) (hm : 0 < m) :
    (BridgeX.rootHorizonBit (Nat.sqrt X) k=1 ↔ (births k).card=4*(k-1)) ∧
    (BridgeX.rootBit k j=1 ↔
      ∀ h l : ℕ, 0 < h → h < k → l < 4*h → root k j ≠ root h l) ∧
    Nat.card {z : ℂ // classA k z=0 ∨ classB k z=0}=4*k ∧
    root k j=root (m*k) (m*j) ∧
    w (root k j)^k=(Polarization.norm j:ℂ) ∧
    Polarization.norm (m*j)=(Polarization.norm j)^m ∧
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 :=
  ⟨native_prime_capacity X k hk hX,native_root_birth k j hk hj,
    root_count k hk,root_transport k j m hk hm hj,native_root_norm k j hk,
    polarity_transport m j,phase_transport m j⟩

end TASA.GenezeII.Unified

#print axioms TASA.GenezeII.Unified.native_primitive_bit
#print axioms TASA.GenezeII.Unified.native_birth_bit
#print axioms TASA.GenezeII.Unified.native_root_birth
#print axioms TASA.GenezeII.Unified.register_project20
#print axioms TASA.GenezeII.Unified.register_project30
#print axioms TASA.GenezeII.Unified.register_project4
#print axioms TASA.GenezeII.Unified.register_phase_read
#print axioms TASA.GenezeII.Unified.natural_crt60
#print axioms TASA.GenezeII.Unified.integer_crt60
#print axioms TASA.GenezeII.Unified.register_joint_exact
#print axioms TASA.GenezeII.Unified.register_transport_addresses
#print axioms TASA.GenezeII.Unified.native_mod30_projection
#print axioms TASA.GenezeII.Unified.native_mod30_read
#print axioms TASA.GenezeII.Unified.native_prime_capacity
#print axioms TASA.GenezeII.Unified.native_primitive_transport
#print axioms TASA.GenezeII.Unified.native_root_norm
#print axioms TASA.GenezeII.Unified.native_new_root_not_inherited
#print axioms TASA.GenezeII.Unified.unified_generation
