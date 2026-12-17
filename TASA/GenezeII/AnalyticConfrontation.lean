import TASA.GenezeII.Unified
import TASA.GenezeDual
import TASA.ClosureAudit
import Mathlib

/-! G.26: exact comparison of native generation with specified analytic
readouts. The binomial carrier and the zeta function are different
objects; no equivalence between their zero sets is assumed. -/
namespace TASA.GenezeII.AnalyticConfrontation
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance
open TASA.GenezeII.PrimePattern
open TASA.GenezeII.Unified
open TASA.AppendixY
open Polynomial

noncomputable section

-- Exact native residual is a recoverable record of the occupancy,
-- not a stochastic error term.
theorem residue_native_read (m n : ℕ) :
    Reference.residue m (n+1)-Reference.residue m n+Reference.capacity m =
      (m:ℤ)*BridgeX.rootBit (n+1) m := by
  rw [BridgeX.rootBit_eq]
  exact Reference.residue_recover_bit m n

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

-- A concrete collision: the same complex point has different local
-- birth and sign data at two depths.
theorem inherited_point_collision : root 1 1=root 2 2 := by
  simpa using root_transport 1 1 2 (by decide) (by decide) (by decide)

theorem inherited_birth_collision : 1 ∈ births 1 ∧ 2 ∉ births 2 := by
  rw [mem_births,mem_births]
  decide

theorem inherited_class_collision :
    classB 1 (root 1 1)=0 ∧ classA 2 (root 2 2)=0 :=
  ⟨root_odd_B 1 0 (by decide),root_even_A 2 1 (by decide)⟩

theorem no_depth_free_birth_decoder :
    ¬ ∃ d : ℂ → Prop, ∀ k j : ℕ, 0 < k → j < 4*k →
      (d (root k j) ↔ j ∈ births k) := by
  rintro ⟨d,hd⟩
  have h1 := (hd 1 1 (by decide) (by decide)).mpr inherited_birth_collision.1
  rw [inherited_point_collision] at h1
  exact inherited_birth_collision.2 ((hd 2 2 (by decide) (by decide)).mp h1)

theorem no_depth_free_polarity_decoder :
    ¬ ∃ d : ℂ → ℤ, ∀ k j : ℕ, 0 < k → j < 4*k →
      d (root k j)=Polarization.norm j := by
  rintro ⟨d,hd⟩
  have h1 := hd 1 1 (by decide) (by decide)
  have h2 := hd 2 2 (by decide) (by decide)
  rw [inherited_point_collision] at h1
  have h := h1.symm.trans h2
  have hn1 : Polarization.norm 1 = -1 := Polarization.norm_odd 0
  have hn2 : Polarization.norm 2 = 1 := Polarization.norm_even 1
  rw [hn1,hn2] at h
  norm_num at h

-- Logarithmic coordinates for the native carrier only.
def spectralZ (s : ℂ) : ℂ := Complex.exp (-(Real.log 2 : ℂ)*s)

theorem two_exp_log : Complex.exp (Real.log 2 : ℂ)=2 := by
  rw [← Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

theorem w_spectralZ (s : ℂ) :
    w (spectralZ s)=Complex.exp ((Real.log 2 : ℂ)*(1-2*s)) := by
  calc
    w (spectralZ s) = 2*Complex.exp (2*(-(Real.log 2 : ℂ)*s)) := by
      unfold w spectralZ
      rw [← Complex.exp_nat_mul _ 2]
      norm_num
    _ = Complex.exp (Real.log 2 : ℂ)*Complex.exp (2*(-(Real.log 2 : ℂ)*s)) := by
      rw [two_exp_log]
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      ring

theorem carrier_critical_line (k : ℕ) (hk : 0 < k) (s : ℂ)
    (hz : classA k (spectralZ s)=0 ∨ classB k (spectralZ s)=0) :
    s.re=1/2 := by
  have he := (spectrum_union k (spectralZ s)).mpr hz
  rw [w_spectralZ,← Complex.exp_nat_mul] at he
  have hn : ‖Complex.exp ((↑(2*k):ℂ)*((Real.log 2:ℂ)*(1-2*s)))‖ =
      ‖Complex.exp 0‖ := by rw [he,Complex.exp_zero]
  have hr := Complex.norm_exp_eq_iff_re_eq.mp hn
  have hR : (2*(k:ℝ))*(Real.log 2*(1-2*s.re))=0 := by
    have htwoR : (2:ℂ).re=2 := rfl
    have htwoI : (2:ℂ).im=0 := rfl
    simp only [Complex.mul_re,Complex.sub_re,Complex.natCast_re,Complex.natCast_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.zero_re,
      htwoR,htwoI,zero_mul,mul_zero,sub_zero] at hr
    push_cast at hr
    exact hr
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h1 := (mul_eq_zero.mp hR).resolve_left (by positivity)
  have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hl)
  linarith only [h2]

theorem native_half_zero (k : ℕ) : classA k (spectralZ (1/2))=0 := by
  apply (classA_zero _ _).mpr
  rw [w_spectralZ]
  have he : (1:ℂ)-2*(1/2)=0 := by norm_num
  rw [he,mul_zero,Complex.exp_zero,one_pow]

-- Euler derivative of the carrier retains its depth at a zero.
def carrierPoly (k : ℕ) : ℂ[X] := 1-C ((4:ℂ)^k)*X^(4*k)
def eulerD (f : ℂ[X]) : ℂ[X] := X*f.derivative

theorem carrier_eval (k : ℕ) (z : ℂ) :
    (carrierPoly k).eval z=1-w z^(2*k) := by
  unfold carrierPoly
  rw [w_power]
  simp only [eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X]
  have he : (2:ℂ)^(2*k)=(4:ℂ)^k := by
    rw [pow_mul]
    norm_num
  rw [he,show 2*(2*k)=4*k by omega]

theorem carrier_euler_at_root (k : ℕ) (hk : 0 < k) (z : ℂ)
    (hz : classA k z=0 ∨ classB k z=0) :
    (eulerD (carrierPoly k)).eval z= -((4*k:ℕ):ℂ) := by
  have he := (spectrum_union k z).mpr hz
  have hc : (4:ℂ)^k*z^(4*k)=1 := by
    have hh := carrier_eval k z
    rw [he,sub_self] at hh
    simp [carrierPoly] at hh
    exact (sub_eq_zero.mp hh).symm
  unfold eulerD carrierPoly
  rw [derivative_sub,derivative_one,derivative_C_mul_X_pow,zero_sub]
  simp only [eval_mul,eval_X,eval_neg,eval_C,eval_pow]
  have hpow : z*z^(4*k-1)=z^(4*k) := by
    rw [← pow_succ',show 4*k-1+1=4*k by omega]
  calc
    _ = -((4*k:ℕ):ℂ)*((4:ℂ)^k*(z*z^(4*k-1))) := by ring
    _ = _ := by rw [hpow,hc,mul_one]

-- Previously certified comparisons, retained with their exact domains.
theorem analytic_chain_zero_collision :
    ¬ ∃ d : Set ℂ → ℕ → ℤ,
      ∀ ps : List ℕ, Operations.validLayers ps →
        ∀ a : ℕ, 0 < a →
          d (TASA.AppendixY.Spectrum.stripZeros (Operations.productImage ps)) a =
            Y_bit a ps.prod :=
  Final.actual_zero_decoder_obstruction

theorem analytic_limit_collision (s : ℂ)
    (hs : s ∈ TASA.AppendixY.Spectrum.stripZeros riemannZeta) :
    (∀ j, TASA.Geneze.chainImage j s=0) ∧ (1:ℂ) ≠ 0 :=
  TASA.Geneze.spectral_limit_obstruction s hs

theorem point_derivative_obstruction :
    ¬ ∃ d : ℚ → ℚ, ∀ f, TASA.W15_eval (TASA.W15_D f)=d (TASA.W15_eval f) :=
  TASA.W15_no_point_descent

theorem unit_observation_nonzero {R S : Type*} [Monoid R] [MonoidWithZero S]
    [Nontrivial S] (f : R →* S) (u v : R) (h : u*v=1) :
    f u≠0 := TASA.K29_unit_nonzero f u v h

end
end TASA.GenezeII.AnalyticConfrontation

#print axioms TASA.GenezeII.AnalyticConfrontation.residue_native_read
#print axioms TASA.GenezeII.AnalyticConfrontation.residue_determines_birth
#print axioms TASA.GenezeII.AnalyticConfrontation.residue_generation
#print axioms TASA.GenezeII.AnalyticConfrontation.residue_bound_exact
#print axioms TASA.GenezeII.AnalyticConfrontation.inherited_point_collision
#print axioms TASA.GenezeII.AnalyticConfrontation.inherited_birth_collision
#print axioms TASA.GenezeII.AnalyticConfrontation.inherited_class_collision
#print axioms TASA.GenezeII.AnalyticConfrontation.no_depth_free_birth_decoder
#print axioms TASA.GenezeII.AnalyticConfrontation.no_depth_free_polarity_decoder
#print axioms TASA.GenezeII.AnalyticConfrontation.two_exp_log
#print axioms TASA.GenezeII.AnalyticConfrontation.w_spectralZ
#print axioms TASA.GenezeII.AnalyticConfrontation.carrier_critical_line
#print axioms TASA.GenezeII.AnalyticConfrontation.native_half_zero
#print axioms TASA.GenezeII.AnalyticConfrontation.carrier_eval
#print axioms TASA.GenezeII.AnalyticConfrontation.carrier_euler_at_root
#print axioms TASA.GenezeII.AnalyticConfrontation.analytic_chain_zero_collision
#print axioms TASA.GenezeII.AnalyticConfrontation.analytic_limit_collision
#print axioms TASA.GenezeII.AnalyticConfrontation.point_derivative_obstruction
#print axioms TASA.GenezeII.AnalyticConfrontation.unit_observation_nonzero
