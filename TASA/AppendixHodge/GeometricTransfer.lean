import TASA.AppendixHodge.AlgebraicHistory

/-!
Geometric transfer, in its rational linear comparison layer.
AY and AX model rational algebraic cycles on source and target;
HY and HX model independently specified rational Hodge spaces.
The geometric specialization (proper pushforward, pullback, degree)
is described in APPENDIX-HODGE.md. No existence of a covering
source with a complete algebraic basis for arbitrary X is declared.
-/
namespace UDG.HodgeAudit
open scoped BigOperators

section DegreeTrace
variable {AY AX HY HX : Type*}
  [AddCommGroup AY] [Module ℚ AY] [AddCommGroup AX] [Module ℚ AX]
  [AddCommGroup HY] [Module ℚ HY] [AddCommGroup HX] [Module ℚ HX]

/-- Divide the algebraic pushforward by the generic degree. -/
theorem degree_trace_cycle
    (clY : AY →ₗ[ℚ] HY) (clX : AX →ₗ[ℚ] HX)
    (pushA : AY →ₗ[ℚ] AX) (pushH : HY →ₗ[ℚ] HX)
    (pullH : HX →ₗ[ℚ] HY) (deg : ℚ) (hd : deg ≠ 0)
    (class_rule : ∀ z, clX (pushA z) = pushH (clY z))
    (trace_rule : ∀ x, pushH (pullH x) = deg • x)
    (ρ : HX) (z : AY) (hz : clY z = pullH ρ) :
    clX (deg⁻¹ • pushA z) = ρ := by
  have he : deg⁻¹ * deg = 1 := inv_mul_cancel₀ hd
  rw [map_smul, class_rule, hz, trace_rule, smul_smul, he, one_smul]

/-- Carry out the source reconstruction using the existing native return.
The pushforward is taken on actual cycles, not on their coordinates. -/
theorem native_degree_trace_cycle
    (clY : AY →ₗ[ℚ] HY) (clX : AX →ₗ[ℚ] HX)
    (pushA : AY →ₗ[ℚ] AX) (pushH : HY →ₗ[ℚ] HX)
    (pullH : HX →ₗ[ℚ] HY) (deg : ℚ) (hd : deg ≠ 0)
    (class_rule : ∀ z, clX (pushA z) = pushH (clY z))
    (trace_rule : ∀ x, pushH (pullH x) = deg • x)
    (ρ : HX) (z₁ z₂ : AY) (u : ℚ × ℚ)
    (hz : clY (u.1 • z₁ + u.2 • z₂) = pullH ρ)
    (k : ℕ) (hk : 0 < k) :
    ∃ w : ℚ × ℚ,
      clX (deg⁻¹ • pushA (∑ j ∈ Finset.range (4*k),
        nativeCycleTick z₁ z₂ w j)) = ρ := by
  obtain ⟨w, hw⟩ := native_algebraic_synthesis z₁ z₂ u k hk
  refine ⟨w, ?_⟩
  rw [hw]
  exact degree_trace_cycle clY clX pushA pushH pullH deg hd
    class_rule trace_rule ρ (u.1 • z₁ + u.2 • z₂) hz

/-- A spanning algebraic family on the source suffices. The resulting
target cycle is a native finite history followed by normalized pushforward. -/
theorem native_degree_trace_basis {ι : Type*}
    (clY : AY →ₗ[ℚ] HY) (clX : AX →ₗ[ℚ] HX)
    (pushA : AY →ₗ[ℚ] AX) (pushH : HY →ₗ[ℚ] HX)
    (pullH : HX →ₗ[ℚ] HY) (deg : ℚ) (hd : deg ≠ 0)
    (class_rule : ∀ z, clX (pushA z) = pushH (clY z))
    (trace_rule : ∀ x, pushH (pullH x) = deg • x)
    (Z : ι → AY)
    (source_basis : Submodule.span ℚ (Set.range (fun i => clY (Z i))) = ⊤)
    (k : ℕ) (hk : 0 < k) :
    Function.Surjective clX := by
  have hspan : Submodule.span ℚ (Set.range (fun i => clY (Z i))) ≤
      LinearMap.range clY := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact ⟨Z i, rfl⟩
  rw [source_basis] at hspan
  intro ρ
  have hmem : pullH ρ ∈ LinearMap.range clY :=
    hspan (show pullH ρ ∈ (⊤ : Submodule ℚ HY) by simp)
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hmem
  have hsource : clY ((1 : ℚ) • z + (0 : ℚ) • (0 : AY)) = pullH ρ := by
    simpa using hz
  obtain ⟨w, hw⟩ := native_degree_trace_cycle clY clX pushA pushH pullH deg hd
    class_rule trace_rule ρ z 0 (1, 0) hsource k hk
  exact ⟨deg⁻¹ • pushA (∑ j ∈ Finset.range (4*k),
    nativeCycleTick z 0 w j), hw⟩

end DegreeTrace

section Projection
variable {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The normalized compensation along the projection to projective space. -/
def projectionCompensation (deg : ℚ)
    (pull : V →ₗ[ℚ] W) (push : W →ₗ[ℚ] V) (x : W) : W :=
  x - deg⁻¹ • pull (push x)

theorem projection_compensation_fixed (deg : ℚ)
    (pull : V →ₗ[ℚ] W) (push : W →ₗ[ℚ] V)
    (x : W) (hx : push x = 0) :
    projectionCompensation deg pull push x = x := by
  simp [projectionCompensation, hx]

theorem projection_compensation_kernel (deg : ℚ) (hd : deg ≠ 0)
    (pull : V →ₗ[ℚ] W) (push : W →ₗ[ℚ] V)
    (degree_rule : ∀ y, push (pull y) = deg • y) (x : W) :
    push (projectionCompensation deg pull push x) = 0 := by
  have he : deg⁻¹ * deg = 1 := inv_mul_cancel₀ hd
  rw [projectionCompensation, map_sub, map_smul, degree_rule,
    smul_smul, he, one_smul, sub_self]

end Projection

section Composition
variable {AY AX HY HX AB HB : Type*}
  [AddCommGroup AY] [Module ℚ AY] [AddCommGroup AX] [Module ℚ AX]
  [AddCommGroup HY] [Module ℚ HY] [AddCommGroup HX] [Module ℚ HX]
  [AddCommGroup AB] [Module ℚ AB] [AddCommGroup HB] [Module ℚ HB]

/-- The projection compensation is calculated on algebraic cycles and
commutes with taking their cohomology class. -/
theorem projection_compensation_class
    (clX : AX →ₗ[ℚ] HX) (clB : AB →ₗ[ℚ] HB)
    (gPullA : AB →ₗ[ℚ] AX) (gPushA : AX →ₗ[ℚ] AB)
    (gPullH : HB →ₗ[ℚ] HX) (gPushH : HX →ₗ[ℚ] HB)
    (pull_rule : ∀ a, clX (gPullA a) = gPullH (clB a))
    (push_rule : ∀ z, clB (gPushA z) = gPushH (clX z))
    (e : ℚ) (z : AX) :
    clX (projectionCompensation e gPullA gPushA z) =
      projectionCompensation e gPullH gPushH (clX z) := by
  simp only [projectionCompensation, map_sub, map_smul, pull_rule, push_rule]

/-- Compose both geometric operations with the native finite return.
The vanishing pushforward is the geometric primitive-class identity. -/
theorem native_primitive_trace
    (clY : AY →ₗ[ℚ] HY) (clX : AX →ₗ[ℚ] HX) (clB : AB →ₗ[ℚ] HB)
    (fPushA : AY →ₗ[ℚ] AX) (fPushH : HY →ₗ[ℚ] HX)
    (fPullH : HX →ₗ[ℚ] HY) (d : ℚ) (hd : d ≠ 0)
    (f_class : ∀ z, clX (fPushA z) = fPushH (clY z))
    (f_degree : ∀ x, fPushH (fPullH x) = d • x)
    (gPullA : AB →ₗ[ℚ] AX) (gPushA : AX →ₗ[ℚ] AB)
    (gPullH : HB →ₗ[ℚ] HX) (gPushH : HX →ₗ[ℚ] HB)
    (g_pull : ∀ a, clX (gPullA a) = gPullH (clB a))
    (g_push : ∀ z, clB (gPushA z) = gPushH (clX z))
    (e : ℚ) (ρ : HX) (primitive_readout : gPushH ρ = 0)
    (z₁ z₂ : AY) (u : ℚ × ℚ)
    (source_class : clY (u.1 • z₁ + u.2 • z₂) = fPullH ρ)
    (k : ℕ) (hk : 0 < k) :
    ∃ w : ℚ × ℚ, clX (projectionCompensation e gPullA gPushA
      (d⁻¹ • fPushA (∑ j ∈ Finset.range (4*k),
        nativeCycleTick z₁ z₂ w j))) = ρ := by
  obtain ⟨w, hw⟩ := native_degree_trace_cycle clY clX fPushA fPushH fPullH
    d hd f_class f_degree ρ z₁ z₂ u source_class k hk
  refine ⟨w, ?_⟩
  rw [projection_compensation_class clX clB gPullA gPushA gPullH gPushH
    g_pull g_push, hw]
  exact projection_compensation_fixed e gPullH gPushH ρ primitive_readout

/-- The basis version of the composition: reconstruct on the source
from its spanning algebraic family, then transfer and compensate on X. -/
theorem native_primitive_trace_basis {ι : Type*}
    (clY : AY →ₗ[ℚ] HY) (clX : AX →ₗ[ℚ] HX) (clB : AB →ₗ[ℚ] HB)
    (fPushA : AY →ₗ[ℚ] AX) (fPushH : HY →ₗ[ℚ] HX)
    (fPullH : HX →ₗ[ℚ] HY) (d : ℚ) (hd : d ≠ 0)
    (f_class : ∀ z, clX (fPushA z) = fPushH (clY z))
    (f_degree : ∀ x, fPushH (fPullH x) = d • x)
    (gPullA : AB →ₗ[ℚ] AX) (gPushA : AX →ₗ[ℚ] AB)
    (gPullH : HB →ₗ[ℚ] HX) (gPushH : HX →ₗ[ℚ] HB)
    (g_pull : ∀ a, clX (gPullA a) = gPullH (clB a))
    (g_push : ∀ z, clB (gPushA z) = gPushH (clX z))
    (e : ℚ) (Z : ι → AY)
    (source_basis : Submodule.span ℚ (Set.range (fun i => clY (Z i))) = ⊤)
    (k : ℕ) (hk : 0 < k) :
    ∀ ρ : HX, gPushH ρ = 0 →
      ∃ z : AX, clX (projectionCompensation e gPullA gPushA z) = ρ := by
  intro ρ hρ
  have hs := native_degree_trace_basis clY clX fPushA fPushH fPullH
    d hd f_class f_degree Z source_basis k hk
  obtain ⟨z, hz⟩ := hs ρ
  refine ⟨z, ?_⟩
  rw [projection_compensation_class clX clB gPullA gPushA gPullH gPushH
    g_pull g_push, hz]
  exact projection_compensation_fixed e gPullH gPushH ρ hρ

end Composition

#print axioms degree_trace_cycle
#print axioms native_degree_trace_cycle
#print axioms native_degree_trace_basis
#print axioms projection_compensation_fixed
#print axioms projection_compensation_kernel
#print axioms projection_compensation_class
#print axioms native_primitive_trace
#print axioms native_primitive_trace_basis

end UDG.HodgeAudit
