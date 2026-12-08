import TASAAppendixX.PrimeZoom
import Mathlib.NumberTheory.PrimeCounting

namespace TASAAppendixX
open scoped BigOperators

-- Prefix of the binary raster, counting positive addresses only.
def countNodes (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | X+1 => countNodes M X + occupancy M (X+1)

theorem occupancy_period (M a : ℕ) :
    occupancy M (M+a) = occupancy M a := by
  simp only [occupancy, Nat.Coprime, Nat.gcd_self_add_right]

theorem countNodes_sum (M X : ℕ) :
    countNodes M X + occupancy M 0 =
      ∑ a ∈ Finset.range (X+1), occupancy M a := by
  induction X with
  | zero => simp [countNodes]
  | succ X ih =>
    rw [countNodes,Finset.sum_range_succ,← ih]
    omega

theorem countNodes_cycle (M : ℕ) : countNodes M M = M.totient := by
  have h := countNodes_sum M M
  rw [Finset.sum_range_succ,show occupancy M M = occupancy M 0 by
    simpa only [add_zero] using occupancy_period M 0] at h
  have hs : (∑ a ∈ Finset.range M, occupancy M a) = M.totient := by
    rw [Nat.totient_eq_card_coprime]
    unfold occupancy
    rw [← Finset.sum_filter]
    simp
  rw [hs] at h
  omega

theorem countNodes_add_period (M X : ℕ) :
    countNodes M (M+X)=M.totient+countNodes M X := by
  induction X with
  | zero => simp [countNodes,countNodes_cycle]
  | succ X ih =>
    change countNodes M (M+X) + occupancy M (M+(X+1)) =
      M.totient+(countNodes M X+occupancy M (X+1))
    rw [occupancy_period,ih]
    omega

theorem countNodes_blocks (M k r : ℕ) :
    countNodes M (M*k+r)=k*M.totient+countNodes M r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M*(k+1)+r=M+(M*k+r) by ring,countNodes_add_period,ih]
    ring

-- X.10: exact periodic decomposition in the quotient and the remainder.
theorem X10_count (M X : ℕ) :
    countNodes M X = (X/M)*M.totient + countNodes M (X%M) := by
  calc
    countNodes M X = countNodes M (M*(X/M)+X%M) :=
      congrArg (countNodes M) (Nat.div_add_mod X M).symm
    _ = _ := countNodes_blocks M (X/M) (X%M)

def residual (M X : ℕ) : ℤ :=
  (M : ℤ)*(countNodes M X : ℤ)-(M.totient : ℤ)*(X : ℤ)

def density (M : ℕ) : ℚ := (M.totient : ℚ)/(M : ℚ)
def phaseError (M X : ℕ) : ℚ := (residual M X : ℚ)/(M : ℚ)

theorem X10_residual_period (M X : ℕ) : residual M (M+X)=residual M X := by
  unfold residual
  rw [countNodes_add_period]
  push_cast
  ring

theorem X10_residual_mod (M X : ℕ) : residual M X=residual M (X%M) := by
  unfold residual
  rw [X10_count M X]
  have h : (X : ℤ)=(M : ℤ)*((X/M : ℕ) : ℤ)+((X%M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod X M).symm
  push_cast only [Nat.cast_add, Nat.cast_mul]
  linear_combination -(M.totient : ℤ)*h

theorem X10_density_balance (M X : ℕ) (hM : 0<M) :
    (countNodes M X : ℚ)=density M*(X : ℚ)+phaseError M X := by
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  unfold density phaseError residual
  push_cast
  field_simp [hm]

theorem X10_residual_step (M X : ℕ) :
    residual M (X+1)-residual M X+(M.totient : ℤ) =
      (M : ℤ)*(occupancy M (X+1) : ℤ) := by
  unfold residual
  rw [countNodes]
  push_cast
  ring

theorem X10_residual_inverse (M X : ℕ) (hM : 0<M) :
    (residual M (X+1)-residual M X+(M.totient : ℤ))/(M : ℤ) =
      (occupancy M (X+1) : ℤ) := by
  rw [X10_residual_step]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')

theorem X10_density_zoom (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    density (M*p)=density M*(1-1/(p : ℚ)) := by
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  have hpn : (p : ℚ)≠0 := by exact_mod_cast hp.ne_zero
  unfold density
  rw [Nat.totient_mul hc,Nat.totient_prime hp]
  push_cast [hp.one_lt.le]
  field_simp

-- X.11: exact sum of the removed branch.
theorem X11_count_conservation (M p X : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    countNodes (M*p) X + countNodes M (X/p) = countNodes M X := by
  induction X with
  | zero => simp [countNodes]
  | succ X ih =>
    have hsplit := X7_split_conservation M p (X+1) hp hc
    by_cases hd : p ∣ X+1
    · rw [Nat.succ_div_of_dvd hd]
      simp only [countNodes] at ⊢
      simp only [removedBranch,if_pos hd,Nat.succ_div_of_dvd hd] at hsplit
      omega
    · rw [Nat.succ_div_of_not_dvd hd]
      simp only [countNodes] at ⊢
      simp only [removedBranch,if_neg hd,add_zero] at hsplit
      omega

theorem X11_count_zoom (M p X : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    countNodes (M*p) X = countNodes M X-countNodes M (X/p) := by
  have h := X11_count_conservation M p X hp hc
  omega

theorem X11_residual_zoom (M p X : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    residual (M*p) X = (p : ℤ)*(residual M X-residual M (X/p))+
      (M.totient : ℤ)*((X%p : ℕ) : ℤ) := by
  have hs : (countNodes (M*p) X : ℤ)+(countNodes M (X/p) : ℤ)=
      (countNodes M X : ℤ) := by exact_mod_cast X11_count_conservation M p X hp hc
  have hq : (p : ℤ)*((X/p : ℕ) : ℤ)+((X%p : ℕ) : ℤ)=(X : ℤ) := by
    exact_mod_cast Nat.div_add_mod X p
  have ht : ((p-1 : ℕ) : ℤ)=(p : ℤ)-1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  unfold residual
  rw [Nat.totient_mul hc,Nat.totient_prime hp]
  push_cast only [Nat.cast_mul]
  rw [ht]
  linear_combination (M : ℤ)*(p : ℤ)*hs-(M.totient : ℤ)*hq

-- X.12: the prime count at a finite horizon.
def primeCount : ℕ → ℕ
  | 0 => 0
  | X+1 => primeCount X + if (X+1).Prime then 1 else 0

def Horizon (M h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ M ↔ p≤h)

theorem X12_survivor (M h a : ℕ) (horizon : Horizon M h)
    (ha : 0<a) (hbound : a<(h+1)^2) :
    Nat.Coprime M a ↔ a=1 ∨ (a.Prime ∧ h<a) := by
  by_cases h1 : a=1
  · subst a
    simp
  · by_cases hp : a.Prime
    · have h : Nat.Coprime M a ↔ ¬a∣M := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd
      rw [h,horizon a hp]
      simp [h1,hp,not_le]
    · have hm := Nat.minFac_prime h1
      have hmin : a.minFac≤h := by
        by_contra hh
        have hle : h+1≤a.minFac := by omega
        have hs := Nat.pow_le_pow_left hle 2
        have hs' := Nat.minFac_sq_le_self ha hp
        omega
      have hd : a.minFac ∣ M := (horizon _ hm).mpr hmin
      have hn : ¬Nat.Coprime M a :=
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hm,hd,Nat.minFac_dvd a⟩
      simp [hn,h1,hp]

theorem X12_count_small (M h X : ℕ) (horizon : Horizon M h)
    (hX : 1≤X) (hXh : X≤h) : countNodes M X=1 := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases hz : X=0
    · subst X
      simp [countNodes,occupancy]
    · have hc : ¬Nat.Coprime M (X+1) := by
        have hp := Nat.minFac_prime (by omega : X+1≠1)
        have hle := Nat.minFac_le (by omega : 0<X+1)
        exact Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨_,hp,(horizon _ hp).mpr (hle.trans hXh),Nat.minFac_dvd _⟩
      rw [countNodes,ih (by omega) (by omega)]
      simp [occupancy,hc]

theorem X12_exact_count (M h X : ℕ) (horizon : Horizon M h)
    (hh : 1≤h) (hX : h≤X) (hbound : X<(h+1)^2) :
    countNodes M X+primeCount h=primeCount X+1 := by
  revert hbound
  induction X, hX using Nat.le_induction with
  | base =>
    intro _
    rw [X12_count_small M h h horizon hh (le_refl h)]
    omega
  | succ X hX ih =>
    intro hb
    have hprev : X<(h+1)^2 := by omega
    have hp := ih hprev
    have he := X12_survivor M h (X+1) horizon (by omega) hb
    have he' : Nat.Coprime M (X+1) ↔ (X+1).Prime := by
      simpa only [show X+1≠1 by omega,false_or,show h<X+1 by omega,and_true] using he
    rw [countNodes,primeCount]
    simp only [occupancy,he']
    omega

theorem X12_residual_count (M h X : ℕ) (hM : 0<M)
    (horizon : Horizon M h) (hh : 1≤h) (hX : h≤X) (hbound : X<(h+1)^2) :
    (primeCount X : ℚ)=(primeCount h : ℚ)-1+density M*(X : ℚ)+phaseError M X := by
  have h : (countNodes M X : ℚ)+(primeCount h : ℚ)=(primeCount X : ℚ)+1 := by
    exact_mod_cast X12_exact_count M h X horizon hh hX hbound
  have hb := X10_density_balance M X hM
  linarith

-- Build the primorial directly by successive prime factors.
def horizonProduct : ℕ → ℕ
  | 0 => 1
  | h+1 => horizonProduct h * if (h+1).Prime then h+1 else 1

theorem horizonProduct_pos (h : ℕ) : 0<horizonProduct h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [horizonProduct]
    apply Nat.mul_pos ih
    split_ifs <;> omega

theorem X12_horizonProduct (h : ℕ) : Horizon (horizonProduct h) h := by
  intro p hp
  induction h with
  | zero =>
    simp [horizonProduct,hp.not_dvd_one,show ¬p≤0 by have := hp.pos; omega]
  | succ h ih =>
    rw [horizonProduct,hp.dvd_mul,ih]
    by_cases hprime : (h+1).Prime
    · rw [if_pos hprime,Nat.prime_dvd_prime_iff_eq hp hprime]
      omega
    · rw [if_neg hprime]
      simp only [hp.not_dvd_one,or_false]
      constructor
      · omega
      · intro hh
        by_contra hn
        have he : p=h+1 := by omega
        exact hprime (he ▸ hp)

theorem X12_primeCount_mathlib (X : ℕ) : primeCount X=Nat.primeCounting X := by
  induction X with
  | zero => simp [primeCount]
  | succ X ih =>
    rw [primeCount,ih]
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ Nat.Prime (X+1)]

theorem X12_primorial_count (h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) :
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (horizonProduct h)*(X : ℚ)+phaseError (horizonProduct h) X := by
  rw [← X12_primeCount_mathlib X,← X12_primeCount_mathlib h]
  exact X12_residual_count (horizonProduct h) h X (horizonProduct_pos h)
    (X12_horizonProduct h) hh hX hb

#print axioms X12_horizonProduct
#print axioms X12_primeCount_mathlib
#print axioms X12_primorial_count
-- The removed branches retain the complete finite history of the zoom.
noncomputable def branchCount (j X : ℕ) : ℕ :=
  countNodes (zoomLevel j).val (X / zoomPrime j)

theorem X11_history_count (J X : ℕ) :
    countNodes (zoomLevel J).val X +
      ∑ j ∈ Finset.range J, branchCount j X = X := by
  induction J with
  | zero =>
    simp only [zoomLevel,Finset.range_zero,Finset.sum_empty,add_zero]
    induction X with
    | zero => rfl
    | succ X ih =>
      rw [countNodes,ih]
      simp [occupancy]
  | succ J ih =>
    have hp := X9_zoom_prime J
    have hc : Nat.Coprime (zoomLevel J).val (zoomPrime J) :=
      X9_next_coprime _ _
    have hs := X11_count_conservation (zoomLevel J).val (zoomPrime J) X hp hc
    rw [X9_zoom_mul,Finset.sum_range_succ]
    unfold branchCount at *
    omega

#print axioms X11_history_count
#print axioms X10_count
#print axioms X10_residual_mod
#print axioms X10_residual_inverse
#print axioms X10_density_balance
#print axioms X10_density_zoom
#print axioms X11_count_conservation
#print axioms X11_residual_zoom
#print axioms X12_survivor
#print axioms X12_exact_count
#print axioms X12_residual_count

end TASAAppendixX
