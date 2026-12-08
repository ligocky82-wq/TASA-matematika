import TASAAppendixX.PhaseResidual

namespace TASAAppendixX
open scoped BigOperators

theorem occupancy_le_one (M a : ℕ) : occupancy M a ≤ 1 := by
  unfold occupancy
  split_ifs <;> omega

-- Prefix counting is monotone and one-Lipschitz in the integer address.
theorem countNodes_interval_bounds (M A B : ℕ) (h : A ≤ B) :
    countNodes M A ≤ countNodes M B ∧
      countNodes M B ≤ countNodes M A+(B-A) := by
  induction B,h using Nat.le_induction with
  | base => simp
  | succ B h ih =>
    rw [countNodes]
    have hb := occupancy_le_one M (B+1)
    omega

theorem countNodes_le_address (M X : ℕ) : countNodes M X ≤ X := by
  have h := (countNodes_interval_bounds M 0 X (Nat.zero_le X)).2
  simpa [countNodes] using h

-- The full-period budget bounds both occupied and vacant prefix addresses.
theorem X10_residual_bound_prefix (M r : ℕ) (hr : r ≤ M) :
    |residual M r| ≤ (M.totient : ℤ)*((M : ℤ)-(M.totient : ℤ)) := by
  have h := countNodes_interval_bounds M r M hr
  rw [countNodes_cycle] at h
  have h1 := countNodes_le_address M r
  have h2 := countNodes_le_address M M
  rw [countNodes_cycle] at h2
  have hS : (countNodes M r : ℤ) ≤ (M.totient : ℤ) := by exact_mod_cast h.1
  have hA : (countNodes M r : ℤ) ≤ (r : ℤ) := by exact_mod_cast h1
  have hC : (M.totient : ℤ) ≤ (M : ℤ) := by exact_mod_cast h2
  have hV : (r : ℤ)-(countNodes M r : ℤ) ≤ (M : ℤ)-(M.totient : ℤ) := by
    have hh : (M.totient : ℤ) ≤ (countNodes M r : ℤ)+((M-r : ℕ) : ℤ) := by
      exact_mod_cast h.2
    rw [Nat.cast_sub hr] at hh
    omega
  have hV0 : 0 ≤ (r : ℤ)-(countNodes M r : ℤ) := by omega
  have hVmax : 0 ≤ (M : ℤ)-(M.totient : ℤ) := by omega
  have hs0 : 0 ≤ (countNodes M r : ℤ) := by positivity
  have hc0 : 0 ≤ (M.totient : ℤ) := by positivity
  have hu := mul_le_mul_of_nonneg_right hS hVmax
  have hl := mul_le_mul_of_nonneg_left hV hc0
  have ha := mul_nonneg hc0 hV0
  have hb := mul_nonneg hs0 hVmax
  rw [abs_le]
  unfold residual
  constructor <;> nlinarith only [hu,hl,ha,hb]

theorem X10_residual_bound (M X : ℕ) (hM : 0 < M) :
    |residual M X| ≤ (M.totient : ℤ)*((M : ℤ)-(M.totient : ℤ)) := by
  rw [X10_residual_mod]
  exact X10_residual_bound_prefix M (X%M) (Nat.mod_lt X hM).le

theorem occupancy_reflect (M a : ℕ) (ha : a ≤ M) :
    occupancy M (M-a)=occupancy M a := by
  simp only [occupancy,Nat.Coprime,Nat.gcd_self_sub_right ha]

theorem countNodes_before_period (M : ℕ) (hM : 1 < M) :
    countNodes M (M-1)=M.totient := by
  have h := countNodes_cycle M
  have he : M-1+1=M := by omega
  have hh : countNodes M M=countNodes M (M-1)+occupancy M M := by
    calc
      countNodes M M = countNodes M (M-1+1) := congrArg (countNodes M) he.symm
      _ = _ := by rw [countNodes,he]
  have hz : occupancy M M=0 := by
    simp [occupancy,Nat.Coprime,show M≠1 by omega]
  rw [hh,hz,add_zero] at h
  exact h

theorem X10_count_reflect (M r : ℕ) (hM : 1 < M) (hr : r < M) :
    countNodes M r+countNodes M (M-1-r)=M.totient := by
  induction r with
  | zero => simpa [countNodes] using countNodes_before_period M hM
  | succ r ih =>
    have h := ih (by omega)
    have he : M-1-r=(M-1-(r+1))+1 := by omega
    rw [he,countNodes] at h
    have ho : occupancy M ((M-1-(r+1))+1)=occupancy M (r+1) := by
      rw [show (M-1-(r+1))+1=M-(r+1) by omega]
      exact occupancy_reflect M (r+1) (by omega)
    rw [ho] at h
    rw [countNodes]
    omega

theorem X10_residual_reflect (M r : ℕ) (hM : 1 < M) (hr : r < M) :
    residual M r+residual M (M-1-r)=(M.totient : ℤ) := by
  have hc : (countNodes M r : ℤ)+(countNodes M (M-1-r) : ℤ)=(M.totient : ℤ) := by
    exact_mod_cast X10_count_reflect M r hM hr
  have he : ((M-1-r : ℕ) : ℤ)=(M : ℤ)-1-(r : ℤ) := by
    rw [Nat.cast_sub (by omega : r≤M-1),Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
  unfold residual
  rw [he]
  linear_combination (M : ℤ)*hc

-- Local interval balance and the rational phase correction.
theorem X10_local_interval (M A B : ℕ) (hM : 0 < M) :
    (countNodes M B : ℚ)-(countNodes M A : ℚ) =
      density M*((B : ℚ)-(A : ℚ))+phaseError M B-phaseError M A := by
  have hA := X10_density_balance M A hM
  have hB := X10_density_balance M B hM
  linear_combination hB-hA

theorem X11_phase_zoom (M p X : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    phaseError (M*p) X=phaseError M X-phaseError M (X/p)+
      density M*((X%p : ℕ) : ℚ)/(p : ℚ) := by
  have hh : (residual (M*p) X : ℚ) =
      (p : ℚ)*((residual M X : ℚ)-(residual M (X/p) : ℚ))+
      (M.totient : ℚ)*((X%p : ℕ) : ℚ) := by
    have h := congrArg (fun t : ℤ => (t : ℚ)) (X11_residual_zoom M p X hp hc)
    push_cast at h
    exact h
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  have hpn : (p : ℚ)≠0 := by exact_mod_cast hp.ne_zero
  unfold phaseError density
  rw [hh,Nat.cast_mul]
  field_simp [hm,hpn] <;> ring

-- The complete pointwise branch partition complements the prefix-count history.
theorem X9_history_partition (J a : ℕ) :
    occupancy (zoomLevel J).val a+
      ∑ j ∈ Finset.range J, removedBranch (zoomLevel j).val (zoomPrime j) a=1 := by
  induction J with
  | zero => simp [zoomLevel,occupancy]
  | succ J ih =>
    have hs := X7_split_conservation (zoomLevel J).val (zoomPrime J) a
      (X9_zoom_prime J) (X9_next_coprime _ _)
    rw [X9_zoom_mul,Finset.sum_range_succ]
    omega

#print axioms X10_residual_bound
#print axioms X10_residual_reflect
#print axioms X10_local_interval
#print axioms X11_phase_zoom
#print axioms X9_history_partition

end TASAAppendixX
