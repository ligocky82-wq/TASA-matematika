import TASA.AppendixHodge.Transfer

/-!
Rational comparison model for H^2 of a product of two rectangular elliptic
period lattices. The six coordinates are a₁b₁, a₁a₂, a₁b₂, b₁a₂, b₁b₂, a₂b₂
in the exterior algebra. Parameters r and d encode relative scale and the
common square of the imaginary period. Geometric realization is separate.
-/
namespace UDG.HodgeAudit

abbrev TwoForm := Fin 6 → ℚ
abbrev CycleCoefficients := Fin 4 → ℚ

def periodDefect (r d : ℚ) (v : TwoForm) : ℚ × ℚ :=
  (v 2 + r * v 3, v 4 - r * d * v 1)

def leftAxis : TwoForm := ![1, 0, 0, 0, 0, 0]
def rightAxis : TwoForm := ![0, 0, 0, 0, 0, 1]

-- Pullback of the origin class by the real lattice homomorphism diag(m,n).
def realFiber (p q m n : ℚ) : TwoForm :=
  ![q^2*m*n, 0, -(p*q*m), p*q*n, 0, p^2]

-- Pullback by the imaginary lattice homomorphism [[0,-u],[c,0]].
def imagFiber (p q u c : ℚ) : TwoForm :=
  ![q^2*u*c, p*q*c, 0, 0, p*q*u, p^2]

def nativeRealFiber (j : ℕ) (m n : ℚ) : TwoForm :=
  realFiber ((TASA.orbit j).1 : ℚ) ((TASA.orbit j).2 : ℚ) m n

def nativeImagFiber (j : ℕ) (u c : ℚ) : TwoForm :=
  imagFiber ((TASA.orbit j).1 : ℚ) ((TASA.orbit j).2 : ℚ) u c

theorem native_first_real (m n : ℚ) :
    nativeRealFiber 1 m n = realFiber 1 1 m n := by
  norm_num [nativeRealFiber, TASA.orbit, TASA.T]

theorem native_first_imag (u c : ℚ) :
    nativeImagFiber 1 u c = imagFiber 1 1 u c := by
  norm_num [nativeImagFiber, TASA.orbit, TASA.T]

theorem real_fiber_compatible (r d p q m n : ℚ) (hm : m = r*n) :
    periodDefect r d (realFiber p q m n) = (0,0) := by
  subst m
  apply Prod.ext <;> simp [periodDefect, realFiber]
  all_goals ring

theorem imag_fiber_compatible (r d p q u c : ℚ) (hu : u = r*d*c) :
    periodDefect r d (imagFiber p q u c) = (0,0) := by
  subst u
  apply Prod.ext <;> simp [periodDefect, imagFiber]
  all_goals ring

def cycleSynthesis (m n u c : ℚ) (x : CycleCoefficients) : TwoForm :=
  fun j => x 0 * leftAxis j + x 1 * rightAxis j +
    x 2 * realFiber 1 1 m n j + x 3 * imagFiber 1 1 u c j

def cycleDecoder (m n u c : ℚ) (v : TwoForm) : CycleCoefficients :=
  ![v 0 - (v 3/n)*(m*n) - (v 1/c)*(u*c),
    v 5 - v 3/n - v 1/c, v 3/n, v 1/c]

theorem synthesis_compatible (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (x : CycleCoefficients) :
    periodDefect r d (cycleSynthesis m n u c x) = (0,0) := by
  subst m
  subst u
  apply Prod.ext <;>
    simp [periodDefect, cycleSynthesis, leftAxis, rightAxis, realFiber, imagFiber]
  all_goals ring

theorem period_reconstruct (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (hn : n ≠ 0) (hc : c ≠ 0)
    (v : TwoForm) (hv : periodDefect r d v = (0,0)) :
    cycleSynthesis m n u c (cycleDecoder m n u c v) = v := by
  have h2 : v 2 + r*v 3 = 0 := congrArg Prod.fst hv
  have h4 : v 4 - r*d*v 1 = 0 := congrArg Prod.snd hv
  have hr : (v 3/n)*n = v 3 := div_mul_cancel₀ _ hn
  have hi : (v 1/c)*c = v 1 := div_mul_cancel₀ _ hc
  have hmr : (v 3/n)*m = r*v 3 := by
    calc
      (v 3/n)*m = r*((v 3/n)*n) := by rw [hm]; ring
      _ = r*v 3 := by rw [hr]
  have hneg : (v 3/n)*(-m) = -(r*v 3) := by
    rw [mul_neg, hmr]
  have hui : (v 1/c)*u = r*d*v 1 := by
    calc
      (v 1/c)*u = r*d*((v 1/c)*c) := by rw [hu]; ring
      _ = r*d*v 1 := by rw [hi]
  funext j
  fin_cases j
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber]
    ring
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber, hi]
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber,
      hneg, hmr]
    linarith
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber, hr]
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber, hui]
    linarith
  · simp [cycleSynthesis, cycleDecoder, leftAxis, rightAxis, realFiber, imagFiber]
    ring

-- Exact image equality for the independent period readout, for all rational parameters.
theorem period_image_eq (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (hn : n ≠ 0) (hc : c ≠ 0)
    (v : TwoForm) :
    periodDefect r d v = (0,0) ↔ ∃ x : CycleCoefficients,
      cycleSynthesis m n u c x = v := by
  constructor
  · intro hv
    exact ⟨cycleDecoder m n u c v, period_reconstruct r d m n u c hm hu hn hc v hv⟩
  · rintro ⟨x, rfl⟩
    exact synthesis_compatible r d m n u c hm hu x

-- Fixed square-period J cannot be used unchanged for an arbitrary period ratio.
theorem unadapted_imaginary_defect (r : ℚ) (hr : r ≠ 1) :
    periodDefect r 1 (imagFiber 1 1 1 1) ≠ (0,0) := by
  intro h
  have h' := congrArg Prod.snd h
  change imagFiber 1 1 1 1 4 - r*1*imagFiber 1 1 1 1 1 = 0 at h'
  have h4 : imagFiber 1 1 1 1 4 = 1 := by
    change (1 : ℚ)*1*1 = 1
    norm_num
  have h1 : imagFiber 1 1 1 1 1 = 1 := by
    change (1 : ℚ)*1*1 = 1
    norm_num
  rw [h4, h1] at h'
  apply hr
  linarith

-- The two axes and the real branch have zero aa coordinate; the adapted imaginary
-- branch does not. This checks that the missing coordinate is not erased by readout.
theorem imaginary_not_real_span (m n u c : ℚ) (hc : c ≠ 0) :
    ¬ ∃ a b t : ℚ, (fun j => a*leftAxis j + b*rightAxis j +
      t*realFiber 1 1 m n j) = imagFiber 1 1 u c := by
  rintro ⟨a,b,t,h⟩
  have hh := congrFun h (1 : Fin 6)
  apply hc
  simpa [leftAxis, rightAxis, realFiber, imagFiber] using hh.symm

-- Exact intersection pairing in the oriented six-coordinate exterior basis.
def intersection (v w : TwoForm) : ℚ :=
  v 0*w 5 + v 5*w 0 - v 1*w 4 - v 4*w 1 + v 2*w 3 + v 3*w 2

def unequalCycle : Fin 4 → TwoForm :=
  ![leftAxis, rightAxis, nativeRealFiber 1 2 1, nativeImagFiber 1 2 1]

def unequalGram : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => intersection (unequalCycle i) (unequalCycle j)

def unequalGramInv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-2, 0, 1/2, 1/2; 0, -1/2, 1/4, 1/4;
    1/2, 1/4, -1/4, 0; 1/2, 1/4, 0, -1/4]

theorem unequal_gram_value :
    unequalGram = !![0,1,1,1;1,0,2,2;1,2,0,4;1,2,4,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unequalGram, unequalCycle, native_first_real, native_first_imag,
      intersection, leftAxis, rightAxis, realFiber, imagFiber]
  all_goals norm_num

theorem unequal_gram_inverse :
    unequalGram * unequalGramInv = 1 ∧ unequalGramInv * unequalGram = 1 := by
  rw [unequal_gram_value]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [unequalGramInv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

#print axioms native_first_real
#print axioms native_first_imag
#print axioms real_fiber_compatible
#print axioms imag_fiber_compatible
#print axioms synthesis_compatible
#print axioms period_reconstruct
#print axioms period_image_eq
#print axioms unadapted_imaginary_defect
#print axioms imaginary_not_real_span
#print axioms unequal_gram_value
#print axioms unequal_gram_inverse

end UDG.HodgeAudit
