import TASA.AppendixHodge.Period

/-! Exterior-square derivation of the rational period readout.
The comparison uses elementary finite coordinate identities. -/
namespace UDG.HodgeAudit

abbrev OneForm := Fin 4 → ℚ

def wedgeTwo (a b : OneForm) : TwoForm :=
  ![a 0*b 1-a 1*b 0, a 0*b 2-a 2*b 0, a 0*b 3-a 3*b 0,
    a 1*b 2-a 2*b 1, a 1*b 3-a 3*b 1, a 2*b 3-a 3*b 2]

-- The rationally scaled complex-structure operator in the period basis.
def periodJScaled (r d : ℚ) (a : OneForm) : OneForm :=
  ![r*a 1, -r*d*a 0, a 3, -r^2*d*a 2]

def exteriorJScaled (r d : ℚ) (v : TwoForm) : TwoForm :=
  ![0, v 2+r*v 3, r*v 4-r^2*d*v 1, v 4-r*d*v 1,
    -r*d*v 2-r^2*d*v 3, 0]

theorem periodJ_square (r d : ℚ) (a : OneForm) :
    periodJScaled r d (periodJScaled r d a) =
      fun j => -(r^2*d)*a j := by
  funext j
  fin_cases j <;> simp [periodJScaled] <;> ring

-- The induced operator is derived by the exterior Leibniz law on all pairs.
theorem exterior_J_from_wedge (r d : ℚ) (a b : OneForm) :
    exteriorJScaled r d (wedgeTwo a b) =
      fun j => wedgeTwo (periodJScaled r d a) b j +
        wedgeTwo a (periodJScaled r d b) j := by
  funext j
  fin_cases j <;> simp [exteriorJScaled, wedgeTwo, periodJScaled] <;> ring

theorem real_fiber_from_wedge (p q m n : ℚ) :
    realFiber p q m n =
      wedgeTwo ![q*m,0,-p,0] ![0,q*n,0,-p] := by
  funext j
  fin_cases j <;> simp [realFiber, wedgeTwo] <;> ring

theorem imag_fiber_from_wedge (p q u c : ℚ) :
    imagFiber p q u c =
      wedgeTwo ![0,-(q*u),-p,0] ![q*c,0,0,-p] := by
  funext j
  fin_cases j <;> simp [imagFiber, wedgeTwo] <;> ring

-- The full and compressed readouts have equal kernels.
theorem exterior_readout_kernel (r d : ℚ) (v : TwoForm) :
    exteriorJScaled r d v = 0 ↔ periodDefect r d v = (0,0) := by
  constructor
  · intro h
    have h1 := congrFun h (1 : Fin 6)
    have h3 := congrFun h (3 : Fin 6)
    apply Prod.ext
    · simpa [exteriorJScaled, periodDefect] using h1
    · simpa [exteriorJScaled, periodDefect] using h3
  · intro h
    have h1 : v 2+r*v 3 = 0 := congrArg Prod.fst h
    have h3 : v 4-r*d*v 1 = 0 := congrArg Prod.snd h
    funext j
    fin_cases j
    · simp [exteriorJScaled]
    · simpa [exteriorJScaled] using h1
    · change r*v 4-r^2*d*v 1 = 0
      calc
        r*v 4-r^2*d*v 1 = r*(v 4-r*d*v 1) := by ring
        _ = 0 := by rw [h3, mul_zero]
    · simpa [exteriorJScaled] using h3
    · change -r*d*v 2-r^2*d*v 3 = 0
      calc
        -r*d*v 2-r^2*d*v 3 = (-r*d)*(v 2+r*v 3) := by ring
        _ = 0 := by rw [h1, mul_zero]
    · simp [exteriorJScaled]

theorem exterior_cycle_image_eq (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (hn : n ≠ 0) (hc : c ≠ 0)
    (v : TwoForm) :
    exteriorJScaled r d v = 0 ↔ ∃ x : CycleCoefficients,
      cycleSynthesis m n u c x = v :=
  (exterior_readout_kernel r d v).trans
    (period_image_eq r d m n u c hm hu hn hc v)

theorem cycle_decoder_left_inverse (m n u c : ℚ) (hn : n ≠ 0) (hc : c ≠ 0)
    (x : CycleCoefficients) :
    cycleDecoder m n u c (cycleSynthesis m n u c x) = x := by
  have hr : x 2*n/n = x 2 := by field_simp [hn]
  have hi : x 3*c/c = x 3 := by field_simp [hc]
  funext j
  fin_cases j <;>
    simp [cycleDecoder, cycleSynthesis, leftAxis, rightAxis,
      realFiber, imagFiber, hr, hi] <;> ring

theorem cycle_synthesis_injective (m n u c : ℚ) (hn : n ≠ 0) (hc : c ≠ 0) :
    Function.Injective (cycleSynthesis m n u c) := by
  intro x y h
  have h' := congrArg (cycleDecoder m n u c) h
  simpa only [cycle_decoder_left_inverse m n u c hn hc] using h'

#print axioms periodJ_square
#print axioms exterior_J_from_wedge
#print axioms real_fiber_from_wedge
#print axioms imag_fiber_from_wedge
#print axioms exterior_readout_kernel
#print axioms exterior_cycle_image_eq
#print axioms cycle_decoder_left_inverse
#print axioms cycle_synthesis_injective

end UDG.HodgeAudit
