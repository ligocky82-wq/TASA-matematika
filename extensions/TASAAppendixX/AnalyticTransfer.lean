import TASAAppendixX.PhaseResidual
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed

namespace TASAAppendixX
open scoped BigOperators

-- A positive-address word has a zero constant coefficient.
def positiveWord (M n : ℕ) : ℤ :=
  if n=0 then 0 else (occupancy M n : ℤ)

def encodeWord (w : ℕ → ℤ) : PowerSeries ℤ := PowerSeries.mk w
noncomputable def decodeWord (F : PowerSeries ℤ) (n : ℕ) : ℤ := PowerSeries.coeff ℤ n F

theorem X13_inverse (w : ℕ → ℤ) : decodeWord (encodeWord w)=w := by
  funext n
  exact PowerSeries.coeff_mk n w

theorem X13_encode_injective : Function.Injective encodeWord := by
  intro u v h
  have he := congrArg decodeWord h
  rw [X13_inverse,X13_inverse] at he
  exact he

theorem X13_encode_surjective : Function.Surjective encodeWord := by
  intro F
  refine ⟨decodeWord F,?_⟩
  apply PowerSeries.ext
  intro n
  simp [encodeWord,decodeWord]

def rasterSeries (M : ℕ) : PowerSeries ℤ := encodeWord (positiveWord M)

theorem X13_raster_read (M n : ℕ) (hn : 0<n) :
    decodeWord (rasterSeries M) n = (occupancy M n : ℤ) := by
  rw [rasterSeries,X13_inverse]
  exact if_neg hn.ne'

theorem positiveWord_period (M n : ℕ) (hn : 0<n) :
    positiveWord M (M+n)=positiveWord M n := by
  have h : M+n≠0 := by omega
  simp only [positiveWord,if_neg h,if_neg hn.ne',occupancy_period]

-- The rational numerator is an actual finite polynomial.
noncomputable def numerator (M : ℕ) : Polynomial ℤ :=
  PowerSeries.trunc (M+1) (rasterSeries M)

theorem X13_numerator (M : ℕ) (_hM : 0<M) :
    rasterSeries M * (1-(PowerSeries.X : PowerSeries ℤ)^M) =
      (numerator M : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
    Polynomial.coeff_coe,numerator,PowerSeries.coeff_trunc]
  simp only [rasterSeries,encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n<M
  · simp [Nat.not_le_of_gt hn,show n<M+1 by omega]
  · have hle : M≤n := by omega
    by_cases he : n=M
    · subst n
      simp [positiveWord]
    · have hgt : M<n := by omega
      have hp := positiveWord_period M (n-M) (by omega)
      rw [show M+(n-M)=n by omega] at hp
      simp only [if_pos hle,if_neg (show ¬n<M+1 by omega),hp,sub_self]

-- Dilation is substitution X -> X^p, defined directly on coefficients.
noncomputable def dilate (p : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (fun n => if p∣n then decodeWord F (n/p) else 0)

theorem dilate_coeff (p : ℕ) (F : PowerSeries ℤ) (n : ℕ) :
    decodeWord (dilate p F) n = if p∣n then decodeWord F (n/p) else 0 := by
  rw [dilate,X13_inverse]

theorem X14_formal_split (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    rasterSeries (M*p) = rasterSeries M-dilate p (rasterSeries M) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (rasterSeries (M*p)) n =
    decodeWord (rasterSeries M-dilate p (rasterSeries M)) n
  have hsub : decodeWord (rasterSeries M-dilate p (rasterSeries M)) n =
      decodeWord (rasterSeries M) n-decodeWord (dilate p (rasterSeries M)) n :=
    map_sub (PowerSeries.coeff ℤ n) _ _
  rw [hsub,dilate_coeff]
  simp only [rasterSeries,X13_inverse]
  by_cases hn : n=0
  · subst n
    simp [positiveWord]
  · have hnpos : 0<n := Nat.pos_of_ne_zero hn
    simp only [positiveWord,if_neg hn]
    by_cases hd : p∣n
    · have hdiv : 0<n/p := Nat.div_pos (Nat.le_of_dvd hnpos hd) hp.pos
      simp only [if_pos hd,if_neg hdiv.ne']
      have h := X7_split_conservation M p n hp hc
      simp only [removedBranch,if_pos hd] at h
      have hi : (occupancy (M*p) n : ℤ)+(occupancy M (n/p) : ℤ) =
          (occupancy M n : ℤ) := by exact_mod_cast h
      omega
    · simp only [if_neg hd,sub_zero]
      have h := X7_split_conservation M p n hp hc
      simp only [removedBranch,if_neg hd,add_zero] at h
      exact_mod_cast h

-- A known dilation factor is reversible on the zero-constant subspace.
theorem X14_zoom_injective (p : ℕ) (hp : 1<p)
    (F G : PowerSeries ℤ) (hF : decodeWord F 0=0) (hG : decodeWord G 0=0)
    (he : F-dilate p F=G-dilate p G) : F=G := by
  have h : ∀ n : ℕ, decodeWord F n=decodeWord G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n
        exact hF.trans hG.symm
      · have hh := congrArg (fun S => decodeWord S n) he
        change PowerSeries.coeff ℤ n (F-dilate p F) =
          PowerSeries.coeff ℤ n (G-dilate p G) at hh
        rw [map_sub,map_sub] at hh
        change decodeWord F n-decodeWord (dilate p F) n =
          decodeWord G n-decodeWord (dilate p G) n at hh
        rw [dilate_coeff,dilate_coeff] at hh
        by_cases hd : p∣n
        · have hlt : n/p<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
          rw [if_pos hd,if_pos hd,ih _ hlt] at hh
          omega
        · rw [if_neg hd,if_neg hd] at hh
          omega
  exact PowerSeries.ext h

-- Realization as a complex analytic power series, not just formal coefficients.
noncomputable def complexSeries (M : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (positiveWord M n : ℂ))

noncomputable def analyticRaster (M : ℕ) (z : ℂ) : ℂ := (complexSeries M).sum z

theorem X13_radius (M : ℕ) : (1 : ENNReal) ≤ (complexSeries M).radius := by
  have hb : ∀ n : ℕ, ‖complexSeries M n‖ * ((1 : NNReal) : ℝ)^n ≤ 1 := by
    intro n
    rw [complexSeries,FormalMultilinearSeries.ofScalars_norm]
    unfold positiveWord occupancy
    split_ifs <;> norm_num
  have h := (complexSeries M).le_radius_of_bound 1 hb
  simpa using h

theorem X13_analytic_ball (M : ℕ) :
    HasFPowerSeriesOnBall (analyticRaster M) (complexSeries M) 0 1 := by
  refine ⟨X13_radius M,by norm_num,?_⟩
  intro y hy
  rw [zero_add]
  exact (complexSeries M).hasSum (EMetric.ball_subset_ball (X13_radius M) hy)

theorem X13_analytic_at_zero (M : ℕ) : AnalyticAt ℂ (analyticRaster M) 0 :=
  (X13_analytic_ball M).analyticAt

theorem X13_complex_coeff (M n : ℕ) :
    (complexSeries M).coeff n = (positiveWord M n : ℂ) :=
  FormalMultilinearSeries.coeff_ofScalars

-- Equality of analytic germs recovers the complete positive-address raster.
theorem X13_analytic_faithful (M N : ℕ)
    (h : ∀ᶠ z in nhds (0 : ℂ), analyticRaster M z = analyticRaster N z) :
    positiveWord M = positiveWord N := by
  have he := (X13_analytic_ball M).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (X13_analytic_ball N).hasFPowerSeriesAt h
  funext n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  change (complexSeries M).coeff n = (complexSeries N).coeff n at hc
  rw [X13_complex_coeff,X13_complex_coeff] at hc
  exact_mod_cast hc

theorem X13_analytic_inverse (M N : ℕ)
    (h : ∀ᶠ z in nhds (0 : ℂ), analyticRaster M z = analyticRaster N z)
    (n : ℕ) (hn : 0<n) : occupancy M n=occupancy N n := by
  have he := congrFun (X13_analytic_faithful M N h) n
  simp only [positiveWord,if_neg hn.ne'] at he
  exact_mod_cast he

-- Evaluation of the discrete coefficient word as a convergent complex series.
theorem X13_hasSum_word (M : ℕ) (z : ℂ)
    (hz : z ∈ EMetric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => (positiveWord M n : ℂ)*z^n) (analyticRaster M z) := by
  have hs := (complexSeries M).hasSum (EMetric.ball_subset_ball (X13_radius M) hz)
  simpa only [analyticRaster,complexSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using hs

def dilatedTerm (M p : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if p∣n then (positiveWord M (n/p) : ℂ)*z^n else 0

theorem dilatedTerm_mul (M p : ℕ) (hp : 0<p) (z : ℂ) (k : ℕ) :
    dilatedTerm M p z (p*k) = (positiveWord M k : ℂ)*(z^p)^k := by
  simp only [dilatedTerm,if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp,pow_mul]

theorem X14_hasSum_dilate (M p : ℕ) (hp : 0<p) (z : ℂ)
    (hzp : z^p ∈ EMetric.ball (0 : ℂ) 1) :
    HasSum (dilatedTerm M p z) (analyticRaster M (z^p)) := by
  have hi : Function.Injective (fun k : ℕ => p*k) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp h
  have hout : ∀ n ∉ Set.range (fun k : ℕ => p*k), dilatedTerm M p z n=0 := by
    intro n hn
    have hd : ¬p∣n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    exact if_neg hd
  apply (hi.hasSum_iff hout).mp
  have hs := X13_hasSum_word M (z^p) hzp
  change HasSum (fun k : ℕ => dilatedTerm M p z (p*k)) (analyticRaster M (z^p))
  simpa only [dilatedTerm_mul M p hp z] using hs

-- The analytic identity is an equality of actual complex values on convergence balls.
theorem X14_analytic_split (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p)
    (z : ℂ) (hz : z ∈ EMetric.ball (0 : ℂ) 1)
    (hzp : z^p ∈ EMetric.ball (0 : ℂ) 1) :
    analyticRaster (M*p) z = analyticRaster M z-analyticRaster M (z^p) := by
  have hs := (X13_hasSum_word M z hz).sub (X14_hasSum_dilate M p hp.pos z hzp)
  have he : (fun n : ℕ => (positiveWord M n : ℂ)*z^n-dilatedTerm M p z n) =
      fun n : ℕ => (positiveWord (M*p) n : ℂ)*z^n := by
    funext n
    have hh := congrArg (fun F : PowerSeries ℤ => decodeWord F n) (X14_formal_split M p hp hc)
    change PowerSeries.coeff ℤ n (rasterSeries (M*p)) =
      PowerSeries.coeff ℤ n (rasterSeries M-dilate p (rasterSeries M)) at hh
    rw [map_sub] at hh
    change decodeWord (rasterSeries (M*p)) n =
      decodeWord (rasterSeries M) n-decodeWord (dilate p (rasterSeries M)) n at hh
    rw [dilate_coeff] at hh
    simp only [rasterSeries,X13_inverse] at hh
    by_cases hd : p∣n
    · simp only [if_pos hd] at hh
      have hhC : (positiveWord (M*p) n : ℂ) =
          (positiveWord M n : ℂ)-(positiveWord M (n/p) : ℂ) := by exact_mod_cast hh
      rw [dilatedTerm,if_pos hd,hhC,sub_mul]
    · simp only [if_neg hd,sub_zero] at hh
      rw [dilatedTerm,if_neg hd,sub_zero,hh]
  rw [he] at hs
  exact (X13_hasSum_word (M*p) z hz).unique hs

-- Finite recovery of one coefficient, using only the image and a known p.
-- At each step the address strictly decreases, so n units of fuel suffice.
noncomputable def recoverCoeff (p : ℕ) (D : PowerSeries ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0 else
      decodeWord D n + if p∣n then recoverCoeff p D fuel (n/p) else 0

theorem X14_recoverCoeff (p : ℕ) (hp : 1<p) (F : PowerSeries ℤ)
    (hF : decodeWord F 0=0) (fuel n : ℕ) (hn : n≤fuel) :
    recoverCoeff p (F-dilate p F) fuel n = decodeWord F n := by
  induction fuel generalizing n with
  | zero =>
    have he : n=0 := by omega
    subst n
    exact hF.symm
  | succ fuel ih =>
    by_cases hz : n=0
    · subst n
      simp only [recoverCoeff,if_pos rfl,hF]
    · have hsub : decodeWord (F-dilate p F) n =
          decodeWord F n-decodeWord (dilate p F) n :=
        map_sub (PowerSeries.coeff ℤ n) _ _
      rw [recoverCoeff,if_neg hz,hsub,dilate_coeff]
      by_cases hd : p∣n
      · have hlt : n/p<n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp
        simp only [if_pos hd,ih (n/p) (by omega)]
        ring
      · simp only [if_neg hd,sub_zero,add_zero]

noncomputable def recoverSeries (p : ℕ) (D : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (fun n => recoverCoeff p D n n)

theorem X14_explicit_inverse (p : ℕ) (hp : 1<p) (F : PowerSeries ℤ)
    (hF : decodeWord F 0=0) : recoverSeries p (F-dilate p F)=F := by
  apply PowerSeries.ext
  intro n
  change decodeWord (recoverSeries p (F-dilate p F)) n = decodeWord F n
  rw [recoverSeries,X13_inverse]
  exact X14_recoverCoeff p hp F hF n n (le_refl n)

theorem X14_raster_inverse (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    recoverSeries p (rasterSeries (M*p))=rasterSeries M := by
  rw [X14_formal_split M p hp hc]
  apply X14_explicit_inverse p hp.one_lt
  rw [rasterSeries,X13_inverse]
  simp [positiveWord]

-- The disk is closed under every positive integral power.
theorem unitDisk_iff (z : ℂ) :
    z ∈ EMetric.ball (0 : ℂ) 1 ↔ ‖z‖<1 := by
  rw [← ENNReal.ofReal_one,Metric.emetric_ball,Metric.mem_ball,dist_zero_right]

theorem unitDisk_pow (z : ℂ) (hz : ‖z‖<1) (k : ℕ) (hk : k≠0) :
    z^k ∈ EMetric.ball (0 : ℂ) 1 := by
  rw [unitDisk_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz hk

theorem X14_analytic_split_disk (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p)
    (z : ℂ) (hz : ‖z‖<1) :
    analyticRaster (M*p) z = analyticRaster M z-analyticRaster M (z^p) :=
  X14_analytic_split M p hp hc z ((unitDisk_iff z).mpr hz)
    (unitDisk_pow z hz p hp.ne_zero)

-- Finite telescoping identity, with its exact remaining term.
theorem X14_analytic_inverse_partial (M p : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) (z : ℂ) (hz : ‖z‖<1) (K : ℕ) :
    (∑ k ∈ Finset.range K, analyticRaster (M*p) (z^(p^k))) +
      analyticRaster M (z^(p^K)) = analyticRaster M z := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hzK : ‖z^(p^K)‖<1 :=
      (unitDisk_iff _).mp (unitDisk_pow z hz (p^K) (pow_ne_zero _ hp.ne_zero))
    have h := X14_analytic_split_disk M p hp hc (z^(p^K)) hzK
    rw [Finset.sum_range_succ,pow_succ p K,pow_mul,h]
    have hi : (∑ k ∈ Finset.range K, analyticRaster (M*p) (z^(p^k))) +
        analyticRaster M (z^(p^K)) = analyticRaster M z := ih
    linear_combination hi

theorem analyticRaster_zero (M : ℕ) : analyticRaster M 0=0 := by
  have hs := X13_hasSum_word M 0 ((unitDisk_iff 0).mpr (by norm_num))
  have he : (fun n : ℕ => (positiveWord M n : ℂ)*(0 : ℂ)^n) = fun _ => 0 := by
    funext n
    by_cases hn : n=0
    · subst n
      simp [positiveWord]
    · simp [zero_pow hn]
  rw [he] at hs
  exact hs.unique hasSum_zero

-- The explicit inverse series converges in its natural ordering.
theorem X14_analytic_inverse_limit (M p : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) (z : ℂ) (hz : ‖z‖<1) :
    Filter.Tendsto
      (fun K : ℕ => ∑ k ∈ Finset.range K, analyticRaster (M*p) (z^(p^k)))
      Filter.atTop (nhds (analyticRaster M z)) := by
  have hzlim : Filter.Tendsto (fun K : ℕ => z^(p^K)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp
      (Nat.tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
  have hcM := (X13_analytic_at_zero M).continuousAt
  have hr : Filter.Tendsto (fun K : ℕ => analyticRaster M (z^(p^K)))
      Filter.atTop (nhds (0 : ℂ)) := by
    have hh := hcM.tendsto.comp hzlim
    rw [analyticRaster_zero] at hh
    exact hh
  have he : (fun K : ℕ => ∑ k ∈ Finset.range K, analyticRaster (M*p) (z^(p^k))) =
      fun K => analyticRaster M z-analyticRaster M (z^(p^K)) := by
    funext K
    exact eq_sub_of_add_eq (X14_analytic_inverse_partial M p hp hc z hz K)
  rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hr :
    Filter.Tendsto (fun K : ℕ => analyticRaster M z-analyticRaster M (z^(p^K)))
      Filter.atTop (nhds (analyticRaster M z-0)))

-- X.16: finite rational evaluation has an explicit nonzero polynomial kernel.
noncomputable def sampleFactors : List (ℤ × ℤ) → Polynomial ℤ
  | [] => 1
  | (c,d)::xs => (Polynomial.C d*Polynomial.X-Polynomial.C c)*sampleFactors xs

noncomputable def collisionPolynomial (xs : List (ℤ × ℤ)) : Polynomial ℤ :=
  Polynomial.X*sampleFactors xs

theorem sampleFactors_nonzero (xs : List (ℤ × ℤ))
    (h : ∀ v ∈ xs, v.2≠0) : sampleFactors xs≠0 := by
  induction xs with
  | nil => simp [sampleFactors]
  | cons v xs ih =>
    rcases v with ⟨c,d⟩
    have hd : d≠0 := h (c,d) (by simp)
    have ht : ∀ v ∈ xs, v.2≠0 := fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hf : (Polynomial.C d*Polynomial.X-Polynomial.C c : Polynomial ℤ)≠0 := by
      intro hz
      have he := congrArg (fun P : Polynomial ℤ => P.coeff 1) hz
      apply hd
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_one,
        mul_one,Polynomial.coeff_C,one_ne_zero,if_false,sub_zero,Polynomial.coeff_zero] at he
      exact he
    exact mul_ne_zero hf (ih ht)

theorem X16_polynomial_nonzero (xs : List (ℤ × ℤ))
    (h : ∀ v ∈ xs, v.2≠0) : collisionPolynomial xs≠0 :=
  mul_ne_zero Polynomial.X_ne_zero (sampleFactors_nonzero xs h)

theorem X16_zero_constant (xs : List (ℤ × ℤ)) :
    (collisionPolynomial xs).coeff 0=0 := by
  simp [collisionPolynomial,Polynomial.coeff_mul]

theorem sampleFactors_eval_zero (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d) ∈ xs) :
    (sampleFactors xs).eval₂ (Int.castRingHom ℚ) ((c : ℚ)/(d : ℚ))=0 := by
  induction xs with
  | nil => simp at hm
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    rw [sampleFactors,Polynomial.eval₂_mul]
    rcases List.mem_cons.mp hm with he | ht
    · cases he
      have hdq : (d : ℚ)≠0 := by exact_mod_cast hd
      apply mul_eq_zero_of_left
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      change (d : ℚ)*((c : ℚ)/(d : ℚ))-(c : ℚ)=0
      field_simp [hdq]
    · rw [ih ht,mul_zero]

theorem X16_sample_collision (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d)∈xs) :
    (collisionPolynomial xs).eval₂ (Int.castRingHom ℚ) ((c : ℚ)/(d : ℚ))=0 := by
  rw [collisionPolynomial,Polynomial.eval₂_mul,sampleFactors_eval_zero xs c d hd hm,mul_zero]

#print axioms X13_inverse
#print axioms X13_numerator
#print axioms X14_formal_split
#print axioms X14_zoom_injective
#print axioms X13_analytic_ball
#print axioms X13_complex_coeff
#print axioms X13_analytic_faithful
#print axioms X13_analytic_inverse
#print axioms X13_hasSum_word
#print axioms X14_analytic_split
#print axioms X14_explicit_inverse
#print axioms X14_raster_inverse
#print axioms X14_analytic_inverse_partial
#print axioms X14_analytic_inverse_limit
#print axioms X16_polynomial_nonzero
#print axioms X16_sample_collision

end TASAAppendixX
