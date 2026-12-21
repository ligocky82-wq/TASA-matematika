import TASA.AppendixHodge.Period

/-! Exterior-square derivation of the rational period readout.
The comparison uses elementary finite coordinate identities. -/
namespace UDG.HodgeAudit

-- Coordinate interface to the existing native four-register orientation.
def quadRead (a : OneForm) : NativeQuad := (a 0, a 1, a 2, a 3)
def quadWrite (v : NativeQuad) : OneForm := ![v.1,v.2.1,v.2.2.1,v.2.2.2]

theorem quad_read_write (v : NativeQuad) : quadRead (quadWrite v) = v := by
  rcases v with ⟨a,b,c,d⟩
  simp [quadRead, quadWrite]

-- Scale the output of the already verified rightJ; no separate rotation.
def scaledNativeRightJ (r d : ℚ) (v : NativeQuad) : NativeQuad :=
  let w := TASA.GenezeII.Phase.rightJ v
  (-(r*w.1), -(r*d*w.2.1), -w.2.2.1, -(r^2*d*w.2.2.2))

theorem scaled_native_return (r d : ℚ) (v : NativeQuad) :
    scaledNativeRightJ r d (scaledNativeRightJ r d v) =
      TASA.GenezeII.Phase.scale (-(r^2*d)) v := by
  calc
    scaledNativeRightJ r d (scaledNativeRightJ r d v) =
        TASA.GenezeII.Phase.scale (r^2*d)
          (TASA.GenezeII.Phase.rightJ (TASA.GenezeII.Phase.rightJ v)) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      all_goals simp only [scaledNativeRightJ, TASA.GenezeII.Phase.rightJ,
        TASA.GenezeII.Phase.scale]
      all_goals ring
    _ = TASA.GenezeII.Phase.scale (-(r^2*d)) v := by
      rw [TASA.GenezeII.Phase.rightJ_square]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      all_goals simp only [TASA.GenezeII.Phase.scale]
      all_goals ring

-- The complex-geometric period operator is the readout of that native map.
def periodJScaled (r d : ℚ) (a : OneForm) : OneForm :=
  quadWrite (scaledNativeRightJ r d (quadRead a))

theorem periodJ_native_coordinates (r d : ℚ) (a : OneForm) :
    periodJScaled r d a = ![r*a 1, -r*d*a 0, a 3, -r^2*d*a 2] := by
  funext j
  fin_cases j <;> simp [periodJScaled, quadRead, quadWrite, scaledNativeRightJ,
    TASA.GenezeII.Phase.rightJ]
  all_goals ring

def exteriorJScaled (r d : ℚ) (v : TwoForm) : TwoForm :=
  ![0, v 2+r*v 3, r*v 4-r^2*d*v 1, v 4-r*d*v 1,
    -r*d*v 2-r^2*d*v 3, 0]

theorem periodJ_square (r d : ℚ) (a : OneForm) :
    periodJScaled r d (periodJScaled r d a) =
      fun j => -(r^2*d)*a j := by
  unfold periodJScaled
  rw [quad_read_write, scaled_native_return]
  funext j
  fin_cases j <;> simp [quadRead, quadWrite, TASA.GenezeII.Phase.scale]

-- The induced operator is derived by the exterior Leibniz law on all pairs.
theorem exterior_J_from_wedge (r d : ℚ) (a b : OneForm) :
    exteriorJScaled r d (wedgeTwo a b) =
      fun j => wedgeTwo (periodJScaled r d a) b j +
        wedgeTwo a (periodJScaled r d b) j := by
  funext j
  fin_cases j <;> simp [exteriorJScaled, wedgeTwo, periodJ_native_coordinates]
  all_goals ring

theorem real_fiber_from_wedge (p q m n : ℚ) :
    realFiber p q m n =
      wedgeTwo ![q*m,0,-p,0] ![0,q*n,0,-p] := by
  funext j
  fin_cases j <;> simp [realFiber, wedgeTwo]
  all_goals ring

theorem oriented_fiber_from_wedge (p q u c : ℚ) :
    orientedFiber p q u c =
      wedgeTwo ![0,-(q*u),-p,0] ![q*c,0,0,-p] := by
  simp [orientedFiber, latticeFiber, native_oriented_lattice_coordinates]

-- The full and compressed readouts have equal kernels.
theorem exterior_readout_kernel (r d : ℚ) (v : TwoForm) :
    exteriorJScaled r d v = 0 ↔ periodDefect r d v = (0,0) := by
  constructor
  · intro h
    have h1 : v 2+r*v 3 = 0 := congrFun h (1 : Fin 6)
    have h3 : v 4-r*d*v 1 = 0 := congrFun h (3 : Fin 6)
    exact Prod.ext h1 h3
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
      realFiber, oriented_fiber_coordinates, hr, hi]
  all_goals ring

theorem cycle_synthesis_injective (m n u c : ℚ) (hn : n ≠ 0) (hc : c ≠ 0) :
    Function.Injective (cycleSynthesis m n u c) := by
  intro x y h
  have h' := congrArg (cycleDecoder m n u c) h
  simpa only [cycle_decoder_left_inverse m n u c hn hc] using h'

#print axioms quad_read_write
#print axioms scaled_native_return
#print axioms periodJ_native_coordinates
#print axioms periodJ_square
#print axioms exterior_J_from_wedge
#print axioms real_fiber_from_wedge
#print axioms oriented_fiber_from_wedge
#print axioms exterior_readout_kernel
#print axioms exterior_cycle_image_eq
#print axioms cycle_decoder_left_inverse
#print axioms cycle_synthesis_injective

end UDG.HodgeAudit
