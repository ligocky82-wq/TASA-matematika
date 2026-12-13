import TASA.AppendixYZoom

namespace TASA.AppendixY.Spectrum

-- X.10.3: the actual Euler factor, not an arbitrary nonzero multiplier.
noncomputable def eulerFactor (p : ℝ) (s : ℂ) : ℂ :=
  1 - (p : ℂ)^(-s)

theorem power_norm_lt_one (p : ℝ) (hp : 1 < p) (s : ℂ)
    (hs : 0 < s.re) : ‖(p : ℂ)^(-s)‖ < 1 := by
  have hp0 : 0 < p := by linarith
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  rw [Complex.cpow_def_of_ne_zero hpc, ← Complex.ofReal_log (le_of_lt hp0),
    Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, zero_mul, sub_zero]
  have h := mul_pos (Real.log_pos hp) hs
  linarith only [h, show Real.log p * (-s.re) = -(Real.log p * s.re) by ring]

theorem eulerFactor_nonzero (p : ℝ) (hp : 1 < p) (s : ℂ)
    (hs : 0 < s.re) : eulerFactor p s ≠ 0 := by
  unfold eulerFactor
  apply sub_ne_zero.mpr
  intro he
  have hn := power_norm_lt_one p hp s hs
  rw [← he, norm_one] at hn
  exact (lt_irrefl _ hn)

def stripZeros (f : ℂ → ℂ) : Set ℂ :=
  {s | 0 < s.re ∧ s.re < 1 ∧ f s = 0}

theorem strip_zeros_invariant (f : ℂ → ℂ) (p : ℝ) (hp : 1 < p) :
    stripZeros (fun s => eulerFactor p s * f s) = stripZeros f := by
  ext s
  change (0 < s.re ∧ s.re < 1 ∧ eulerFactor p s * f s = 0) ↔
    (0 < s.re ∧ s.re < 1 ∧ f s = 0)
  constructor
  · rintro ⟨hs,ht,hz⟩
    exact ⟨hs,ht,(mul_eq_zero.mp hz).resolve_left (eulerFactor_nonzero p hp s hs)⟩
  · rintro ⟨hs,ht,hz⟩
    exact ⟨hs,ht,by rw [hz,mul_zero]⟩

-- The two layers are labelled by their actual Pell bits.
def layerBit (b : Bool) : ℤ := Y_bit 7 (if b then 210 else 30)
noncomputable def layerImage (f : ℂ → ℂ) (b : Bool) : ℂ → ℂ :=
  if b then (fun s => eulerFactor 7 s * f s) else f

theorem layer_bits : layerBit false = 1 ∧ layerBit true = 0 := by
  exact Y_concrete_split

theorem layer_zero_collision (f : ℂ → ℂ) :
    stripZeros (layerImage f false) = stripZeros (layerImage f true) := by
  exact (strip_zeros_invariant f 7 (by norm_num)).symm

-- No decoder on the zero set alone distinguishes this change of resolution.
theorem no_zero_decoder (f : ℂ → ℂ) :
    ¬ ∃ d : Set ℂ → ℤ, ∀ b : Bool, d (stripZeros (layerImage f b)) = layerBit b := by
  rintro ⟨d,hd⟩
  have h0 := hd false
  have h1 := hd true
  rw [layer_bits.1] at h0
  rw [layer_bits.2, ← layer_zero_collision f] at h1
  omega

-- Exact arithmetic side of X.10.3.  This is the actual coefficient split.
theorem layer_coefficient_split (a : ℕ) (ha : 0 < a) :
    Y_bit a 210 = Y_bit a 30 -
      (if 7 ∣ a then Y_bit (a/7) 30 else 0) := by
  exact Zoom.bit_split a 30 7 ha (by decide) (by decide)

-- The audit combines the analytic multiplier identity and native witness.
-- Identification with the continued Dirichlet series is the X.10.3
-- analytic bridge; this theorem does not assume or prove RH.
theorem spectrum_audit (f : ℂ → ℂ) :
    stripZeros (layerImage f false) = stripZeros (layerImage f true) ∧
    layerBit false ≠ layerBit true ∧
    (∀ a : ℕ, 0 < a → Y_bit a 210 = Y_bit a 30 -
      (if 7 ∣ a then Y_bit (a/7) 30 else 0)) := by
  refine ⟨layer_zero_collision f, ?_, layer_coefficient_split⟩
  rw [layer_bits.1, layer_bits.2]
  decide

#print axioms eulerFactor_nonzero
#print axioms strip_zeros_invariant
#print axioms no_zero_decoder
#print axioms spectrum_audit

end TASA.AppendixY.Spectrum
