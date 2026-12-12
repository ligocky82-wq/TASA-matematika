import TASAAppendixX.AnalyticTransfer
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace TASAAppendixX
open scoped BigOperators

-- A positive periodic word is specified by one block, indexed from 1 to m.
def weightedWord (m : ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n=0 then 0 else w ((n-1)%m+1)

theorem weightedWord_period (m : ℕ) (w : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    weightedWord m w (m+n)=weightedWord m w n := by
  unfold weightedWord
  rw [if_neg (by omega : m+n≠0),if_neg hn.ne']
  have he : m+n-1=(n-1)+m := by omega
  rw [he,Nat.add_mod_right]

theorem weightedWord_first (m : ℕ) (w : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hm : n ≤ m) : weightedWord m w n=w n := by
  unfold weightedWord
  rw [if_neg hn.ne',Nat.mod_eq_of_lt (by omega : n-1 < m),show n-1+1=n by omega]

noncomputable def weightedAnalytic (m : ℕ) (w : ℕ → ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (weightedWord m w n : ℂ)*z^n

noncomputable def blockTerm (m : ℕ) (w : ℕ → ℤ) (z : ℂ) (r n : ℕ) : ℂ :=
  if 0 < n ∧ (n-1)%m=r then (w (r+1) : ℂ)*z^n else 0

-- Each residue class is an ordinary geometric progression.
theorem blockTerm_hasSum (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ)
    (z : ℂ) (hz : ‖z‖ < 1) (r : ℕ) (hr : r < m) :
    HasSum (blockTerm m w z r)
      ((w (r+1) : ℂ)*z^(r+1)*(1-z^m)⁻¹) := by
  have hi : Function.Injective (fun k : ℕ => r+1+m*k) := by
    intro i j he
    change r+1+m*i=r+1+m*j at he
    have hh : m*i=m*j := Nat.add_left_cancel he
    exact Nat.eq_of_mul_eq_mul_left hm hh
  have hout : ∀ n ∉ Set.range (fun k : ℕ => r+1+m*k), blockTerm m w z r n=0 := by
    intro n hn
    unfold blockTerm
    apply if_neg
    rintro ⟨hnpos,hmod⟩
    apply hn
    refine ⟨(n-1)/m,?_⟩
    change r+1+m*((n-1)/m)=n
    have hd := Nat.mod_add_div (n-1) m
    rw [hmod] at hd
    omega
  apply (hi.hasSum_iff hout).mp
  have hzm : ‖z^m‖ < 1 :=
    (unitDisk_iff _).mp (unitDisk_pow z hz m hm.ne')
  have hs := (hasSum_geometric_of_norm_lt_one hzm).mul_left ((w (r+1) : ℂ)*z^(r+1))
  change HasSum (fun k : ℕ => blockTerm m w z r (r+1+m*k)) _
  have he : (fun k : ℕ => blockTerm m w z r (r+1+m*k)) =
      (fun k : ℕ => ((w (r+1) : ℂ)*z^(r+1))*(z^m)^k) := by
    funext k
    unfold blockTerm
    have hmod : (r+1+m*k-1)%m=r := by
      rw [show r+1+m*k-1=r+m*k by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    rw [if_pos ⟨by omega,hmod⟩,pow_add,pow_mul]
    ring
  rw [he]
  exact hs

theorem blockTerm_partition (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) (z : ℂ) (n : ℕ) :
    (∑ r ∈ Finset.range m, blockTerm m w z r n) =
      (weightedWord m w n : ℂ)*z^n := by
  by_cases hn : n=0
  · subst n
    simp [blockTerm,weightedWord]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hr : (n-1)%m ∈ Finset.range m :=
      Finset.mem_range.mpr (Nat.mod_lt _ hm)
    rw [Finset.sum_eq_single ((n-1)%m)]
    · simp [blockTerm,weightedWord,hn,hnpos]
    · intro r _ hne
      simp [blockTerm,hnpos,Ne.symm hne]
    · intro hnot
      exact False.elim (hnot hr)

theorem X13_weighted_hasSum (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (weightedWord m w n : ℂ)*z^n)
      ((∑ r ∈ Finset.range m, (w (r+1) : ℂ)*z^(r+1)) / (1-z^m)) := by
  have hs : HasSum (fun n : ℕ => ∑ r ∈ Finset.range m, blockTerm m w z r n)
      (∑ r ∈ Finset.range m, (w (r+1) : ℂ)*z^(r+1)*(1-z^m)⁻¹) :=
    hasSum_sum (fun r hr => blockTerm_hasSum m hm w z hz r (Finset.mem_range.mp hr))
  simp_rw [blockTerm_partition m hm w z] at hs
  rw [← Finset.sum_mul,← div_eq_mul_inv] at hs
  exact hs

theorem X13_weighted_rational (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    weightedAnalytic m w z =
      (∑ r ∈ Finset.range m, (w (r+1) : ℂ)*z^(r+1)) / (1-z^m) :=
  (X13_weighted_hasSum m hm w z hz).tsum_eq

theorem positiveWord_blocks (M : ℕ) (_hM : 0 < M) (r k : ℕ) (hr : 0 < r) :
    positiveWord M (M*k+r)=positiveWord M r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M*(k+1)+r=M+(M*k+r) by ring,positiveWord_period M _ (by omega),ih]

theorem X13_raster_weighted (M : ℕ) (hM : 0 < M) (n : ℕ) :
    weightedWord M (positiveWord M) n=positiveWord M n := by
  by_cases hn : n=0
  · subst n
    simp [weightedWord,positiveWord]
  · unfold weightedWord
    rw [if_neg hn]
    have he : n=M*((n-1)/M)+((n-1)%M+1) := by
      have hh := Nat.div_add_mod (n-1) M
      omega
    conv_rhs => rw [he]
    exact (positiveWord_blocks M hM _ _ (by omega)).symm

theorem X13_raster_rational (M : ℕ) (hM : 0 < M) (z : ℂ) (hz : ‖z‖ < 1) :
    analyticRaster M z =
      (∑ r ∈ Finset.range M, (positiveWord M (r+1) : ℂ)*z^(r+1))/(1-z^M) := by
  have hs := X13_weighted_hasSum M hM (positiveWord M) z hz
  simp_rw [X13_raster_weighted M hM] at hs
  exact (X13_hasSum_word M z ((unitDisk_iff z).mpr hz)).unique hs

-- A polynomial of degree at most m with zero constant coefficient is a block.
theorem polynomial_block_eval (B : Polynomial ℤ) (m : ℕ)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) (z : ℂ) :
    B.eval₂ (Int.castRingHom ℂ) z =
      ∑ r ∈ Finset.range m, (B.coeff (r+1) : ℂ)*z^(r+1) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (by omega : B.natDegree < m+1)]
  rw [Finset.sum_range_succ']
  simp [hzero]

theorem X16_weighted_polynomial (B : Polynomial ℤ) (m : ℕ) (hm : 0 < m)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) (z : ℂ) (hz : ‖z‖ < 1) :
    weightedAnalytic m B.coeff z =
      B.eval₂ (Int.castRingHom ℂ) z/(1-z^m) := by
  rw [X13_weighted_rational m hm B.coeff z hz,polynomial_block_eval B m hdeg hzero]

theorem polynomial_word_nonzero (B : Polynomial ℤ) (m : ℕ)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) (hB : B≠0) :
    weightedWord m B.coeff ≠ (fun _ => 0) := by
  intro he
  apply hB
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hn : n=0
  · rwa [hn]
  · by_cases hnm : n ≤ m
    · have h := congrFun he n
      rw [weightedWord_first m B.coeff n (Nat.pos_of_ne_zero hn) hnm] at h
      exact h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem sampleFactors_complex_zero (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d)∈xs) :
    (sampleFactors xs).eval₂ (Int.castRingHom ℂ) ((c : ℂ)/(d : ℂ))=0 := by
  induction xs with
  | nil => simp at hm
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    rw [sampleFactors,Polynomial.eval₂_mul]
    rcases List.mem_cons.mp hm with he | ht
    · cases he
      have hdc : (d : ℂ)≠0 := by exact_mod_cast hd
      apply mul_eq_zero_of_left
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      change (d : ℂ)*((c : ℂ)/(d : ℂ))-(c : ℂ)=0
      field_simp [hdc]
    · rw [ih ht,mul_zero]

theorem X16_complex_collision (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d)∈xs) :
    (collisionPolynomial xs).eval₂ (Int.castRingHom ℂ) ((c : ℂ)/(d : ℂ))=0 := by
  rw [collisionPolynomial,Polynomial.eval₂_mul,sampleFactors_complex_zero xs c d hd hm,mul_zero]

-- Arbitrary finite rational samples in the disk fail to identify weighted periodic words.
-- The two words are genuinely distinct; both are periodic at every positive address.
theorem X16_periodic_collision (xs : List (ℤ × ℤ))
    (hd : ∀ v ∈ xs, v.2≠0)
    (hz : ∀ v ∈ xs, ‖(v.1 : ℂ)/(v.2 : ℂ)‖ < 1) :
    ∃ (m : ℕ) (w : ℕ → ℤ), 0 < m ∧
      weightedWord m w ≠ (fun _ => 0) ∧
      (∀ n : ℕ, 0 < n → weightedWord m w (m+n)=weightedWord m w n) ∧
      (∀ v ∈ xs, weightedAnalytic m w ((v.1 : ℂ)/(v.2 : ℂ))=0) := by
  let B := collisionPolynomial xs
  let m := B.natDegree+1
  have hm : 0 < m := by dsimp [m]; omega
  have hdeg : B.natDegree ≤ m := by dsimp [m]; omega
  have hzero : B.coeff 0=0 := X16_zero_constant xs
  have hB : B≠0 := X16_polynomial_nonzero xs hd
  refine ⟨m,B.coeff,hm,polynomial_word_nonzero B m hdeg hzero hB,
    fun n hn => weightedWord_period m B.coeff n hn,?_⟩
  intro v hv
  rw [X16_weighted_polynomial B m hm hdeg hzero _ (hz v hv)]
  have he : B.eval₂ (Int.castRingHom ℂ) ((v.1 : ℂ)/(v.2 : ℂ))=0 :=
    X16_complex_collision xs v.1 v.2 (hd v hv) (by cases v; exact hv)
  rw [he,zero_div]

-- X.13 in its full weighted form: coefficient recovery for analytic germs.
noncomputable def weightedComplexSeries (m : ℕ) (w : ℕ → ℤ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (weightedWord m w n : ℂ))

theorem weighted_radius (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    (1 : ENNReal) ≤ (weightedComplexSeries m w).radius := by
  let C : ℝ := ∑ r ∈ Finset.range m, ‖(w (r+1) : ℂ)‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb : ∀ n : ℕ, ‖weightedComplexSeries m w n‖ * ((1 : NNReal) : ℝ)^n ≤ C := by
    intro n
    rw [weightedComplexSeries,FormalMultilinearSeries.ofScalars_norm]
    simp only [NNReal.coe_one,one_pow,mul_one]
    by_cases hn : n=0
    · simp [weightedWord,hn,hC]
    · rw [weightedWord,if_neg hn]
      exact Finset.single_le_sum (f := fun r => ‖(w (r+1) : ℂ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt (n-1) hm))
  simpa using (weightedComplexSeries m w).le_radius_of_bound C hb

theorem X13_weighted_ball (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    HasFPowerSeriesOnBall (weightedAnalytic m w) (weightedComplexSeries m w) 0 1 := by
  refine ⟨weighted_radius m hm w,by norm_num,?_⟩
  intro y hy
  rw [zero_add]
  have hs := X13_weighted_hasSum m hm w y ((unitDisk_iff y).mp hy)
  have hv : weightedAnalytic m w y =
      (∑ r ∈ Finset.range m, (w (r+1) : ℂ)*y^(r+1))/(1-y^m) := hs.tsum_eq
  rw [hv]
  simpa only [weightedComplexSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using hs

theorem X13_weighted_faithful (m : ℕ) (hm : 0 < m) (u v : ℕ → ℤ)
    (h : ∀ᶠ z in nhds (0 : ℂ), weightedAnalytic m u z = weightedAnalytic m v z) :
    weightedWord m u = weightedWord m v := by
  have he := (X13_weighted_ball m hm u).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (X13_weighted_ball m hm v).hasFPowerSeriesAt h
  funext n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  change (weightedComplexSeries m u).coeff n = (weightedComplexSeries m v).coeff n at hc
  simp only [weightedComplexSeries,FormalMultilinearSeries.coeff_ofScalars] at hc
  exact_mod_cast hc

-- Every periodic block has its exact polynomial numerator in the formal ring.
noncomputable def weightedNumerator (m : ℕ) (w : ℕ → ℤ) : Polynomial ℤ :=
  PowerSeries.trunc (m+1) (encodeWord (weightedWord m w))

theorem X13_weighted_formal (m : ℕ) (_hm : 0 < m) (w : ℕ → ℤ) :
    encodeWord (weightedWord m w) * (1-(PowerSeries.X : PowerSeries ℤ)^m) =
      (weightedNumerator m w : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
    Polynomial.coeff_coe,weightedNumerator,PowerSeries.coeff_trunc]
  simp only [encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n < m
  · simp [Nat.not_le_of_gt hn,show n < m+1 by omega]
  · have hle : m ≤ n := by omega
    by_cases he : n=m
    · subst n
      simp [weightedWord]
    · have hgt : m < n := by omega
      have hp := weightedWord_period m w (n-m) (by omega)
      rw [show m+(n-m)=n by omega] at hp
      simp only [if_pos hle,if_neg (show ¬n < m+1 by omega),hp,sub_self]

theorem X13_polynomial_block_inverse (B : Polynomial ℤ) (m : ℕ)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) :
    weightedNumerator m B.coeff = B := by
  apply Polynomial.ext
  intro n
  rw [weightedNumerator,PowerSeries.coeff_trunc]
  simp only [encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [weightedWord,hzero]
  · by_cases hnm : n ≤ m
    · rw [if_pos (by omega : n < m+1),weightedWord_first m B.coeff n (Nat.pos_of_ne_zero hn) hnm]
    · rw [if_neg (by omega : ¬n < m+1)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < n)).symm

-- Exact degree bound ensures the collision exists for EVERY prescribed period.
theorem sampleFactors_degree (xs : List (ℤ × ℤ)) :
    (sampleFactors xs).natDegree ≤ xs.length := by
  induction xs with
  | nil => simp [sampleFactors]
  | cons v xs ih =>
    rcases v with ⟨c,d⟩
    rw [sampleFactors]
    have h1 : (Polynomial.C d*Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      calc
        _ ≤ (Polynomial.C d : Polynomial ℤ).natDegree +
            (Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have h2 : (Polynomial.C d*Polynomial.X-Polynomial.C c : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp))
    have hh := Polynomial.natDegree_mul_le_of_le h2 ih
    simpa [Nat.add_comm] using hh

theorem collisionPolynomial_degree (xs : List (ℤ × ℤ)) :
    (collisionPolynomial xs).natDegree ≤ xs.length+1 := by
  unfold collisionPolynomial
  have hh := Polynomial.natDegree_mul_le_of_le
    (p := (Polynomial.X : Polynomial ℤ)) (by simp : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1)
    (sampleFactors_degree xs)
  simpa [Nat.add_comm] using hh

theorem X16_fixed_period_collision (xs : List (ℤ × ℤ)) (m : ℕ)
    (hm : xs.length+1 ≤ m) (hd : ∀ v ∈ xs, v.2≠0)
    (hz : ∀ v ∈ xs, ‖(v.1 : ℂ)/(v.2 : ℂ)‖ < 1) :
    ∃ w : ℕ → ℤ, weightedWord m w ≠ (fun _ => 0) ∧
      (∀ n : ℕ, 0 < n → weightedWord m w (m+n)=weightedWord m w n) ∧
      (∀ v ∈ xs, weightedAnalytic m w ((v.1 : ℂ)/(v.2 : ℂ))=0) := by
  let B := collisionPolynomial xs
  have hpos : 0 < m := by omega
  have hdeg : B.natDegree ≤ m := (collisionPolynomial_degree xs).trans hm
  have hzero : B.coeff 0=0 := X16_zero_constant xs
  have hB : B≠0 := X16_polynomial_nonzero xs hd
  refine ⟨B.coeff,polynomial_word_nonzero B m hdeg hzero hB,
    fun n hn => weightedWord_period m B.coeff n hn,?_⟩
  intro v hv
  rw [X16_weighted_polynomial B m hpos hdeg hzero _ (hz v hv)]
  have he : B.eval₂ (Int.castRingHom ℂ) ((v.1 : ℂ)/(v.2 : ℂ))=0 :=
    X16_complex_collision xs v.1 v.2 (hd v hv) (by cases v; exact hv)
  rw [he,zero_div]

#print axioms X13_weighted_ball
#print axioms X13_weighted_faithful
#print axioms X13_weighted_formal
#print axioms X13_polynomial_block_inverse
#print axioms X16_fixed_period_collision
#print axioms X13_weighted_rational
#print axioms X13_raster_rational
#print axioms X16_weighted_polynomial
#print axioms X16_periodic_collision

end TASAAppendixX
