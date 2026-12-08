import TASAAppendixX.PhaseResidual
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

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

theorem X13_numerator (M : ℕ) (hM : 0<M) :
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
#print axioms X16_polynomial_nonzero
#print axioms X16_sample_collision

end TASAAppendixX
