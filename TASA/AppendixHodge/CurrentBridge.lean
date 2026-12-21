import TASA.AppendixHodge.Exterior

/-!
Direct comparison with Deligne, sections 1 and 2: closed currents, the exact
subspace, the rational Hodge subspace, and the cycle class map.
All theorems below concern explicitly supplied comparison maps. The current
interpretation on a smooth projective complex variety is described separately
in APPENDIX-HODGE.md. No geometry-specific surjectivity is assumed as a declaration.
-/
namespace UDG.HodgeAudit

section Currents
variable {A C E H V : Type*}
  [AddCommGroup A] [Module ℚ A]
  [AddCommGroup C] [Module ℚ C]
  [AddCommGroup E] [Module ℚ E]
  [AddCommGroup H] [Module ℚ H]
  [AddCommGroup V] [Module ℚ V]

/-- Passing to the quotient by exact currents gives exactly the desired
surjectivity: the converse is also proved, so compensation is not an
additional requirement. -/
theorem current_compensation_iff_surjective
    (p : C →ₗ[ℚ] H) (d : E →ₗ[ℚ] C) (s : A →ₗ[ℚ] C)
    (hp : Function.Surjective p)
    (hex : ∀ v : C, p v = 0 ↔ ∃ e : E, d e = v) :
    Function.Surjective (p.comp s) ↔
      ∀ v : C, ∃ a : A, ∃ e : E, v - s a = d e := by
  constructor
  · intro hs v
    obtain ⟨a, ha⟩ := hs (p v)
    change p (s a) = p v at ha
    have hz : p (v - s a) = 0 := by rw [map_sub, ha, sub_self]
    obtain ⟨e, he⟩ := (hex (v - s a)).mp hz
    exact ⟨a, e, he.symm⟩
  · intro h y
    obtain ⟨v, hv⟩ := hp y
    obtain ⟨a, e, he⟩ := h v
    have hd : ∀ t : E, p (d t) = 0 :=
      fun t => (hex (d t)).mpr ⟨t, rfl⟩
    refine ⟨a, ?_⟩
    change p (s a) = y
    exact (compensation_readout p d hd v (s a) e he).symm.trans hv

/-- For the canonical quotient the readout is surjective and its kernel
is exactly the exact subspace, without any further hypothesis. -/
theorem exact_quotient_compensation_iff
    (d : E →ₗ[ℚ] C) (s : A →ₗ[ℚ] C) :
    Function.Surjective ((LinearMap.range d).mkQ.comp s) ↔
      ∀ v : C, ∃ a : A, ∃ e : E, v - s a = d e := by
  apply current_compensation_iff_surjective (LinearMap.range d).mkQ d s
  · exact Submodule.mkQ_surjective _
  · intro v
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- Identify the actual ambient range with surjectivity onto the independently
defined Hodge subspace. The compatibility is a commuting class-map square. -/
theorem cycle_range_eq_iff_surjective
    (K : Submodule ℚ V) (cl : A →ₗ[ℚ] V)
    (p : C →ₗ[ℚ] K) (s : A →ₗ[ℚ] C)
    (hcl : ∀ a : A, (p (s a) : V) = cl a) :
    LinearMap.range cl = K ↔ Function.Surjective (p.comp s) := by
  constructor
  · intro h x
    have hx : (x : V) ∈ LinearMap.range cl := by
      rw [h]
      exact x.property
    change ∃ a : A, cl a = (x : V) at hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change (p (s a) : V) = (x : V)
    exact (hcl a).trans ha
  · intro hs
    apply le_antisymm
    · intro v hv
      change ∃ a : A, cl a = v at hv
      obtain ⟨a, ha⟩ := hv
      rw [← ha, ← hcl a]
      exact (p (s a)).property
    · intro v hv
      obtain ⟨a, ha⟩ := hs (⟨v, hv⟩ : K)
      change p (s a) = (⟨v, hv⟩ : K) at ha
      have hh : (p (s a) : V) = v := congrArg Subtype.val ha
      change ∃ a : A, cl a = v
      exact ⟨a, (hcl a).symm.trans hh⟩

/-- Exact statement of the target equality, with no additional condition
beyond the canonical current/cohomology comparison and compensation. -/
theorem deligne_current_compensation_iff
    (K : Submodule ℚ V) (cl : A →ₗ[ℚ] V)
    (p : C →ₗ[ℚ] K) (d : E →ₗ[ℚ] C) (s : A →ₗ[ℚ] C)
    (hp : Function.Surjective p)
    (hex : ∀ v : C, p v = 0 ↔ ∃ e : E, d e = v)
    (hcl : ∀ a : A, (p (s a) : V) = cl a) :
    LinearMap.range cl = K ↔
      ∀ v : C, ∃ a : A, ∃ e : E, v - s a = d e :=
  (cycle_range_eq_iff_surjective K cl p s hcl).trans
    (current_compensation_iff_surjective p d s hp hex)

/-- It is enough to compensate a spanning family, in particular a single
rational basis. There is no need to construct each class separately. -/
theorem spanning_currents_certificate {ι : Type*}
    (p : C →ₗ[ℚ] H) (d : E →ₗ[ℚ] C) (s : A →ₗ[ℚ] C)
    (hd : ∀ e : E, p (d e) = 0)
    (g : ι → C)
    (hg : Submodule.span ℚ (Set.range (fun j => p (g j))) = ⊤)
    (hcomp : ∀ j : ι, ∃ a : A, ∃ e : E, g j - s a = d e) :
    Function.Surjective (p.comp s) := by
  have hle : Submodule.span ℚ (Set.range (fun j => p (g j))) ≤
      LinearMap.range (p.comp s) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    obtain ⟨a, e, he⟩ := hcomp j
    change ∃ z : A, p (s z) = p (g j)
    exact ⟨a, (compensation_readout p d hd (g j) (s a) e he).symm⟩
  rw [hg] at hle
  intro y
  have hy : y ∈ LinearMap.range (p.comp s) :=
    hle (show y ∈ (⊤ : Submodule ℚ H) by simp)
  exact LinearMap.mem_range.mp hy

end Currents

-- An exact native example: audit the missing oriented branch without
-- replacing the native generator or assuming all period directions vanish.
def reducedNativeSynthesis (m n u c : ℚ) (v : TwoForm) : TwoForm :=
  fun j => cycleDecoder m n u c v 0 * leftAxis j +
    cycleDecoder m n u c v 1 * rightAxis j +
    cycleDecoder m n u c v 2 * nativeRealFiber 1 m n j

/-- The nonzero residual is exactly supplied by the adapted native branch.
This derives the correction, rather than assuming it vanishes. -/
theorem native_completion_defect (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (hn : n ≠ 0) (hc : c ≠ 0)
    (v : TwoForm) (hv : periodDefect r d v = (0,0)) :
    (fun j => v j - reducedNativeSynthesis m n u c v j) =
      fun j => (v 1 / c) * nativeOrientedFiber 1 u c j := by
  funext j
  have hr := congrFun (period_reconstruct r d m n u c hm hu hn hc v hv) j
  have hi : cycleDecoder m n u c v 3 = v 1/c := by simp [cycleDecoder]
  calc
    v j - reducedNativeSynthesis m n u c v j =
        cycleSynthesis m n u c (cycleDecoder m n u c v) j -
          reducedNativeSynthesis m n u c v j := by rw [hr]
    _ = (v 1/c) * nativeOrientedFiber 1 u c j := by
      rw [native_first_oriented, ← hi]
      simp only [cycleSynthesis, reducedNativeSynthesis, native_first_real]
      ring

/-- The reduced synthesis has no residual precisely when its missing
coordinate is zero. The full synthesis supplies it for every compatible v. -/
theorem native_reduced_defect_zero_iff (r d m n u c : ℚ)
    (hm : m = r*n) (hu : u = r*d*c) (hn : n ≠ 0) (hc : c ≠ 0)
    (v : TwoForm) (hv : periodDefect r d v = (0,0)) :
    (fun j => v j - reducedNativeSynthesis m n u c v j) = 0 ↔ v 1 = 0 := by
  rw [native_completion_defect r d m n u c hm hu hn hc v hv]
  constructor
  · intro h
    have h1 := congrFun h (1 : Fin 6)
    change v 1/c * nativeOrientedFiber 1 u c 1 = 0 at h1
    rw [native_first_oriented] at h1
    simpa [oriented_fiber_coordinates, div_mul_cancel₀ _ hc] using h1
  · intro hv1
    funext j
    simp [hv1]

#print axioms current_compensation_iff_surjective
#print axioms exact_quotient_compensation_iff
#print axioms cycle_range_eq_iff_surjective
#print axioms deligne_current_compensation_iff
#print axioms spanning_currents_certificate
#print axioms native_completion_defect
#print axioms native_reduced_defect_zero_iff

end UDG.HodgeAudit
