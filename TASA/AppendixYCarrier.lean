import TASA.AppendixYBridgeX

namespace TASA.AppendixY.Carrier

-- X.2: the orientation scalar is an exact observable, not a state code.
theorem orbit_det (n : ℕ) :
    (orbit n).1*(orbit (n+1)).2 -
      (orbit n).2*(orbit (n+1)).1 = (-1 : ℤ)^n := by
  calc
    _ = Q (orbit n) := by
      simpa only [orbit] using G_det_form (orbit n).1 (orbit n).2
    _ = _ := orbit_invariant n

theorem scalar_orbit_collision :
    Q (orbit 2) = Q (orbit 4) ∧ orbit 2 ≠ orbit 4 := by decide

theorem no_scalar_time_decoder :
    ¬ ∃ d : ℤ → ℕ, ∀ n : ℕ, d (Q (orbit n)) = n := by
  rintro ⟨d,hd⟩
  have h2 := hd 2
  have h4 := hd 4
  rw [scalar_orbit_collision.1] at h2
  omega

theorem no_scalar_state_decoder :
    ¬ ∃ d : ℤ → ℤ × ℤ, ∀ n : ℕ, d (Q (orbit n)) = orbit n := by
  rintro ⟨d,hd⟩
  have h := hd 2
  rw [scalar_orbit_collision.1, hd 4] at h
  exact scalar_orbit_collision.2 h.symm

-- The lost state matters for the actual update, not just for identity.
theorem no_scalar_next_coordinate :
    ¬ ∃ d : ℤ → ℤ, ∀ v : ℤ × ℤ, d (Q v) = (T v).1 := by
  rintro ⟨d,hd⟩
  have h1 := hd (3,2)
  have h2 := hd (17,12)
  norm_num [Q,T] at h1 h2
  omega

-- A linear scalar projection of a two-component state has a nontrivial fibre.
-- In particular, changing the coefficient field to Q or R does not fix it.
theorem linear_scalar_not_injective {F : Type*} [Field F] (a b : F) :
    ¬ Function.Injective (fun v : F × F => a*v.1+b*v.2) := by
  intro hi
  by_cases ha : a = 0
  · have he : (1,0 : F × F) = (0,0) :=
      hi (by simp [ha])
    have hf := congrArg Prod.fst he
    exact one_ne_zero hf
  · have he : (b,-a) = (0,0 : F × F) :=
      hi (by dsimp; ring)
    have hf := congrArg Prod.snd he
    exact ha (by simpa using hf)

-- Scalar ratios discard scale; a real scalar ratio cannot repair this fibre.
theorem real_ratio_no_sum :
    ¬ ∃ f : ℝ → ℝ → ℝ, ∀ x y a b : ℝ, 0 < y → 0 < b →
      f (x/y) (a/b) = (x+a)/(y+b) := by
  rintro ⟨f,h⟩
  have h1 := h 1 1 3 2 (by norm_num) (by norm_num)
  have h2 := h 1 1 6 4 (by norm_num) (by norm_num)
  norm_num at h1 h2
  have he : (6:ℝ)/4 = 3/2 := by norm_num
  rw [he] at h2
  linarith

-- X.2.1: adjacent rational addresses have a unit cross determinant.
-- Denominators grow without bound in the original integer carrier.
theorem denominator_growth (n : ℕ) : (n : ℤ) ≤ (orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := G_orbit_growth n
    omega

theorem rational_gap (n : ℕ) (hn : 0 < n) :
    ((orbit n).1 : ℚ)/((orbit n).2 : ℚ) -
      ((orbit (n+1)).1 : ℚ)/((orbit (n+1)).2 : ℚ) =
      ((-1 : ℚ)^n) / (((orbit n).2 : ℚ)*((orbit (n+1)).2 : ℚ)) := by
  have hy : 0 < (orbit n).2 := by
    have hg := denominator_growth n
    omega
  have hz : 0 < (orbit (n+1)).2 := lt_trans hy (G_orbit_growth n)
  have hyq : (0:ℚ) < ((orbit n).2 : ℚ) := by exact_mod_cast hy
  have hzq : (0:ℚ) < ((orbit (n+1)).2 : ℚ) := by exact_mod_cast hz
  have hd : ((orbit n).1 : ℚ)*((orbit (n+1)).2 : ℚ) -
      ((orbit n).2 : ℚ)*((orbit (n+1)).1 : ℚ) = (-1 : ℚ)^n := by
    exact_mod_cast orbit_det n
  field_simp [ne_of_gt hyq, ne_of_gt hzq]
  linarith only [hd]

-- An additional spatial coordinate is a faithful optional embedding.
def embed3 (v : ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1,v.2,0)
def project2 (v : ℤ × ℤ × ℤ) : ℤ × ℤ := (v.1,v.2.1)
def step3 (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1+2*v.2.1,v.1+v.2.1,v.2.2)

theorem embedding_retract (v : ℤ × ℤ) : project2 (embed3 v) = v := by
  cases v
  rfl

theorem embedding_injective : Function.Injective embed3 := by
  intro a b h
  simpa only [embedding_retract] using congrArg project2 h

theorem embedding_intertwines (v : ℤ × ℤ) :
    step3 (embed3 v) = embed3 (T v) := by rfl

-- The entire requested finite prime word is computed on the root carrier.
theorem native_carrier_output (X : ℕ) :
    ∀ a : ℕ, a ≤ X →
      BridgeX.rootHorizonBit (Nat.sqrt X) a =
        if Nat.Prime a then 1 else 0 :=
  fun a ha => BridgeX.X12_root_exact X a ha

#print axioms no_scalar_time_decoder
#print axioms linear_scalar_not_injective
#print axioms real_ratio_no_sum
#print axioms rational_gap
#print axioms native_carrier_output

end TASA.AppendixY.Carrier
