import TASA.AppendixYReference
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.RiemannZeta

open scoped BigOperators

namespace TASA.AppendixY.Operations

noncomputable section

-- X.13: an actual formal series and its inverse coefficient readout.
def wordSeries (b : ℕ → ℤ) : PowerSeries ℤ := PowerSeries.mk b

def readWord (F : PowerSeries ℤ) (n : ℕ) : ℤ := PowerSeries.coeff ℤ n F

theorem read_word (b : ℕ → ℤ) : readWord (wordSeries b) = b := by
  funext n
  exact PowerSeries.coeff_mk n b

theorem word_injective : Function.Injective wordSeries := by
  intro b c h
  have he := congrArg readWord h
  simpa only [read_word] using he

def prefixSeries (m : ℕ) (b : ℕ → ℤ) : PowerSeries ℤ :=
  wordSeries (fun n => if n ≤ m then b n else 0)

-- Equation (46), in the actual ring of formal power series over Z.
theorem finite_period_numerator (m : ℕ) (_hm : 0 < m) (b : ℕ → ℤ)
    (h0 : b 0 = 0) (hper : ∀ a : ℕ, 0 < a → b (a+m) = b a) :
    (1-(PowerSeries.X : PowerSeries ℤ)^m)*wordSeries b = prefixSeries m b := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [prefixSeries, wordSeries, PowerSeries.coeff_mk]
  by_cases hn : n ≤ m
  · by_cases hmn : m ≤ n
    · have he : n=m := by omega
      subst n
      simp [h0]
    · simp [hn,hmn]
  · have hmn : m ≤ n := by omega
    have ha : 0 < n-m := by omega
    have he : n-m+m=n := by omega
    have hb := hper (n-m) ha
    rw [he] at hb
    simp [hn,hmn,hb]

def nativeWord (m n : ℕ) : ℤ := if n=0 then 0 else Y_bit n m

def nativeSeries (m : ℕ) : PowerSeries ℤ := wordSeries (nativeWord m)

theorem native_period_numerator (m : ℕ) (hm : 0 < m) :
    (1-(PowerSeries.X : PowerSeries ℤ)^m)*nativeSeries m =
      prefixSeries m (nativeWord m) := by
  apply finite_period_numerator m hm (nativeWord m)
  · simp [nativeWord]
  · intro a ha
    have hna : a ≠ 0 := by omega
    have hnam : a+m ≠ 0 := by omega
    simp only [nativeWord, if_neg hna, if_neg hnam]
    exact Y_bit_shift a m ha

-- X.14: substitution at z^p in coefficient coordinates.
def dilate (p : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  wordSeries (fun n => if p ∣ n then readWord F (n/p) else 0)

theorem formal_zoom (m p : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    nativeSeries (m*p) = nativeSeries m - dilate p (nativeSeries m) := by
  apply PowerSeries.ext
  intro n
  rw [map_sub]
  simp only [nativeSeries, dilate, readWord, wordSeries, PowerSeries.coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [nativeWord]
  · have ha : 0 < n := Nat.pos_of_ne_zero hn
    simp only [nativeWord, if_neg hn]
    by_cases hd : p ∣ n
    · have hdiv : n/p ≠ 0 := by
        intro hz
        have he := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at he
        exact hn he.symm
      simpa only [if_pos hd, if_neg hdiv] using Zoom.bit_split n m p ha hp hc
    · simpa only [if_neg hd] using Zoom.bit_split n m p ha hp hc

-- X.9.4: both orders of the prime split give the same entire series.
theorem formal_zoom_commutes (m p q : ℕ) :
    nativeSeries ((m*p)*q) = nativeSeries ((m*q)*p) := by
  rw [show (m*p)*q=(m*q)*p by ac_rfl]

-- X.9.5: cumulative counts are inverted by one coefficient difference.
theorem count_series_difference (m : ℕ) :
    (1-(PowerSeries.X : PowerSeries ℤ))*wordSeries (Y_count m) =
      nativeSeries m := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul']
  simp only [wordSeries, nativeSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [Y_count,nativeWord]
  | succ k =>
    have h : ¬ k+1=0 := by omega
    have hs := Zoom.count_succ m k
    simp only [nativeWord, if_neg h, show 1 ≤ k+1 by omega, if_true,
      show k+1-1=k by omega]
    linarith only [hs]

-- General weighted readout: the horizon can be any exact integer root.
theorem weighted_horizon_readout (r : ℕ → ℕ) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (Y_horizonCount (Nat.sqrt (r k)) (r k) : ℚ)/(k+1)) =
    ∑ k ∈ Finset.range K, (Y_primeCount (r k) : ℚ)/(k+1) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [(Y_main_all (r k)).2.1]

-- X.10.3: Dirichlet coefficients and exact multiplication by a prime term.
def dirCoeff (m n : ℕ) : ℂ := (nativeWord m n : ℂ)
def deltaAt (p n : ℕ) : ℂ := if n=p then 1 else 0

theorem dirCoeff_bounded (m n : ℕ) : ‖dirCoeff m n‖ ≤ 1 := by
  unfold dirCoeff nativeWord Y_bit
  split_ifs <;> simp

theorem dir_summable (m : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (dirCoeff m) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => dirCoeff_bounded m n) hs

theorem delta_summable (p : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (deltaAt p) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n _
  unfold deltaAt
  split_ifs <;> simp

theorem delta_read (p : ℕ) (hp : 0 < p) (s : ℂ) :
    LSeries (deltaAt p) s = (p : ℂ)^(-s) := by
  unfold LSeries
  rw [tsum_eq_single p]
  · rw [LSeries.term_def₀ (show deltaAt p 0 = 0 by simp [deltaAt, Nat.ne_of_lt hp])]
    simp [deltaAt]
  · intro n hn
    rw [LSeries.term_def]
    simp [deltaAt, hn]

theorem delta_convolution (p n : ℕ) (hp : 0 < p) (hn : n ≠ 0)
    (f : ℕ → ℂ) :
    LSeries.convolution (deltaAt p) f n = if p ∣ n then f (n/p) else 0 := by
  rw [LSeries.convolution_def]
  change (∑ a ∈ n.divisorsAntidiagonal, deltaAt p a.1 * f a.2) = _
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    have hprod : p*(n/p)=n := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
    have hmem : (p,n/p) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,hn⟩
    rw [Finset.sum_eq_single (p,n/p)]
    · simp [deltaAt]
    · intro a ha hne
      rcases a with ⟨u,v⟩
      by_cases hu : u=p
      · subst u
        have hv : v=n/p :=
          Nat.eq_of_mul_eq_mul_left hp ((Nat.mem_divisorsAntidiagonal.mp ha).1.trans hprod.symm)
        exact (hne (by rw [hv])).elim
      · simp [deltaAt,hu]
    · exact fun h => (h hmem).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a.1 ≠ p := by
      intro he
      apply hd
      exact ⟨a.2,by simpa only [he] using (Nat.mem_divisorsAntidiagonal.mp ha).1.symm⟩
    simp [deltaAt,hne]

-- The actual L-series split (58), with absolute convergence in Re(s)>1.
theorem dirichlet_zoom (m p : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p m)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (dirCoeff (m*p)) s =
      Spectrum.eulerFactor (p : ℝ) s * LSeries (dirCoeff m) s := by
  have he : LSeries (dirCoeff (m*p)) s =
      LSeries (dirCoeff m - LSeries.convolution (deltaAt p) (dirCoeff m)) s := by
    apply LSeries_congr
    intro n hn
    rw [Pi.sub_apply, delta_convolution p n hp.pos hn]
    have ha : 0 < n := Nat.pos_of_ne_zero hn
    have hb := Zoom.bit_split n m p ha hp hc
    unfold dirCoeff nativeWord
    simp only [if_neg hn]
    by_cases hd : p ∣ n
    · have hq : n/p ≠ 0 := by
        intro hz
        have hh := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at hh
        exact hn hh.symm
      simp only [if_pos hd, if_neg hq] at hb ⊢
      exact_mod_cast hb
    · simp only [if_neg hd] at hb ⊢
      exact_mod_cast hb
  rw [he, LSeries_sub (dir_summable m s hs)
    ((delta_summable p s hs).convolution (dir_summable m s hs)),
    LSeries_convolution' (delta_summable p s hs) (dir_summable m s hs),
    delta_read p hp.pos s]
  unfold Spectrum.eulerFactor
  push_cast
  ring

-- Start at the original unit register, not at an assumed filtered zeta.
theorem dirichlet_unit (s : ℂ) (hs : 1 < s.re) :
    LSeries (dirCoeff 1) s = riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · subst n
    simp [LSeries.term_def, Complex.zero_cpow hs0]
  · have hb : Y_bit n 1 = 1 := by
      simp [Y_bit_native n 1 (Nat.pos_of_ne_zero hn)]
    simp [LSeries.term_def, hn, dirCoeff, nativeWord, hb]

-- A list of distinct prime generators, stated as local admissibility.
def validLayers : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ Nat.Coprime p ps.prod ∧ validLayers ps

def productImage : List ℕ → ℂ → ℂ
  | [], s => riemannZeta s
  | p :: ps, s => Spectrum.eulerFactor (p : ℝ) s * productImage ps s

-- Identity (58) for an arbitrary finite admissible chain.
theorem product_image_eq (ps : List ℕ) (hv : validLayers ps) (s : ℂ)
    (hs : 1 < s.re) :
    LSeries (dirCoeff ps.prod) s = productImage ps s := by
  induction ps with
  | nil => exact dirichlet_unit s hs
  | cons p ps ih =>
    have h : Nat.Prime p ∧ Nat.Coprime p ps.prod ∧ validLayers ps := hv
    change LSeries (dirCoeff (p*ps.prod)) s =
      Spectrum.eulerFactor (p:ℝ) s * productImage ps s
    rw [mul_comm p ps.prod, dirichlet_zoom ps.prod p h.1 h.2.1 s hs, ih h.2.2]

theorem product_image_zero_set (ps : List ℕ) (hv : validLayers ps) :
    Spectrum.stripZeros (productImage ps) = Spectrum.stripZeros riemannZeta := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : Nat.Prime p ∧ Nat.Coprime p ps.prod ∧ validLayers ps := hv
    have hp : (1:ℝ) < (p:ℝ) := by exact_mod_cast h.1.one_lt
    change Spectrum.stripZeros (fun s => Spectrum.eulerFactor (p:ℝ) s * productImage ps s) =
      Spectrum.stripZeros riemannZeta
    rw [Spectrum.strip_zeros_invariant (productImage ps) (p:ℝ) hp, ih h.2.2]

-- Concrete family used in Spectrum: the products really represent the
-- Pell coefficients 30 and 210 in the half-plane of absolute convergence.
theorem actual_layers (s : ℂ) (hs : 1 < s.re) :
    LSeries (dirCoeff 30) s = productImage [5,3,2] s ∧
    LSeries (dirCoeff 210) s = productImage [7,5,3,2] s := by
  constructor
  · exact product_image_eq [5,3,2] (by simp only [validLayers]; decide) s hs
  · exact product_image_eq [7,5,3,2] (by simp only [validLayers]; decide) s hs

theorem actual_layer_zero_collision :
    Spectrum.stripZeros (productImage [5,3,2]) =
      Spectrum.stripZeros (productImage [7,5,3,2]) ∧
    Y_bit 7 30 ≠ Y_bit 7 210 := by
  constructor
  · rw [product_image_zero_set [5,3,2] (by simp only [validLayers]; decide),
      product_image_zero_set [7,5,3,2] (by simp only [validLayers]; decide)]
  · rw [Y_concrete_split.1,Y_concrete_split.2]
    decide

#print axioms product_image_eq
#print axioms actual_layers
#print axioms actual_layer_zero_collision

#print axioms finite_period_numerator
#print axioms formal_zoom
#print axioms count_series_difference
#print axioms weighted_horizon_readout
#print axioms dirichlet_zoom

end
end TASA.AppendixY.Operations
