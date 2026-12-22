import TASA.AppendixHodge.Consolidation

/-!
Native finite histories of genuinely supplied algebraic cycles.
The geometric specialization to divisors and the complementary degree is
proved separately in APPENDIX-HODGE.md using Deligne's comparison facts.
-/
namespace UDG.HodgeAudit
open scoped BigOperators

section CycleHistory
variable {A C E H : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]

def nativeCycleState (z₁ z₂ : A) (w : ℚ × ℚ) (j : ℕ) : A :=
  (nativeAction j w).1 • z₁ + (nativeAction j w).2 • z₂

def nativeCycleTick (z₁ z₂ : A) (w : ℚ × ℚ) (j : ℕ) : A :=
  nativeCycleState z₁ z₂ w (j+1) - nativeCycleState z₁ z₂ w j

theorem native_cycle_sum (z₁ z₂ : A) (w : ℚ × ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range N, nativeCycleTick z₁ z₂ w j) =
      nativeCycleState z₁ z₂ w N - nativeCycleState z₁ z₂ w 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold nativeCycleTick
    abel

theorem native_cycle_return (z₁ z₂ : A) (w : ℚ × ℚ) (k : ℕ) :
    (∑ j ∈ Finset.range (4*k), nativeCycleTick z₁ z₂ w j) =
      (nativeReturnDelta k w).1 • z₁ + (nativeReturnDelta k w).2 • z₂ := by
  have h0 : nativeAction 0 w = w := by
    apply Prod.ext <;>
      norm_num [nativeAction, TASA.GenezeII.Phase.p,
        TASA.GenezeII.Phase.q, TASA.GenezeII.Phase.state]
  rw [native_cycle_sum]
  simp only [nativeCycleState, h0, nativeReturnDelta, sub_smul]
  abel

theorem native_algebraic_synthesis (z₁ z₂ : A) (u : ℚ × ℚ)
    (k : ℕ) (hk : 0 < k) :
    ∃ w : ℚ × ℚ, (∑ j ∈ Finset.range (4*k), nativeCycleTick z₁ z₂ w j) =
      u.1 • z₁ + u.2 • z₂ := by
  obtain ⟨w,hw⟩ := native_return_surjective k hk u
  exact ⟨w, by rw [native_cycle_return, hw]⟩

/-- Direct reconstruction of a component of a cut on the same variety.
The actual cut cycle W is the sum of its components with multiplicities.
The existing component identity supplies the residual pair; the native
return reconstructs that component before taking any readout. A readout
which kills W reverses the sign of the retained residual. -/
theorem native_component_return {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℚ) (Z : ι → A) (W : A) (j : ι)
    (hW : (∑ i, m i • Z i) = W)
    (p : A →ₗ[ℚ] H) (hW0 : p W = 0)
    (k : ℕ) (hk : 0 < k) :
    ∃ w : ℚ × ℚ,
      (∑ t ∈ Finset.range (4*k),
        nativeCycleTick W (∑ i ∈ Finset.univ.erase j, m i • Z i) w t) =
          m j • Z j ∧
      p (∑ t ∈ Finset.range (4*k),
        nativeCycleTick W (∑ i ∈ Finset.univ.erase j, m i • Z i) w t) =
          -p (∑ i ∈ Finset.univ.erase j, m i • Z i) := by
  let R : A := ∑ i ∈ Finset.univ.erase j, m i • Z i
  have hc : m j • Z j = W - R := component_compensation m Z W j hW
  obtain ⟨w, hw⟩ := native_algebraic_synthesis W R (1, -1) k hk
  have he : (∑ t ∈ Finset.range (4*k), nativeCycleTick W R w t) =
      W - R := by
    simpa [sub_eq_add_neg] using hw
  refine ⟨w, ?_, ?_⟩
  · exact he.trans hc.symm
  · change p (∑ t ∈ Finset.range (4*k), nativeCycleTick W R w t) = -p R
    rw [he, map_sub, hW0, zero_sub]

/-- A generating family of actual cycles, not a basis of the Hodge space,
is recovered by the native return on each component and residual pair.
Its registered classes span exactly the image of the supplied class map.
No surjectivity of that map is assumed. The cut identities are supplied
by the geometric component construction on the same variety. -/
theorem native_registered_cycle_image_eq {ι : Type*}
    (cl : A →ₗ[ℚ] H) (Z W R : ι → A)
    (hspan : Submodule.span ℚ (Set.range Z) = ⊤)
    (hcut : ∀ i, W i = Z i + R i) (k : ℕ) (hk : 0 < k) :
    ∃ w : ι → ℚ × ℚ,
      (∀ i, (∑ j ∈ Finset.range (4*k),
        nativeCycleTick (W i) (R i) (w i) j) = Z i) ∧
      Submodule.span ℚ (Set.range (fun i => cl
        (∑ j ∈ Finset.range (4*k),
          nativeCycleTick (W i) (R i) (w i) j))) =
        LinearMap.range cl := by
  classical
  have hex : ∀ i : ι, ∃ w : ℚ × ℚ,
      (∑ j ∈ Finset.range (4*k),
        nativeCycleTick (W i) (R i) w j) = Z i := by
    intro i
    obtain ⟨w, hw⟩ := native_algebraic_synthesis (W i) (R i) (1, -1) k hk
    have he : (∑ j ∈ Finset.range (4*k),
        nativeCycleTick (W i) (R i) w j) = W i - R i := by
      simpa [sub_eq_add_neg] using hw
    refine ⟨w, ?_⟩
    rw [he, hcut i, add_sub_cancel_right]
  choose w hw using hex
  refine ⟨w, hw, ?_⟩
  have hf : (fun i => cl (∑ j ∈ Finset.range (4*k),
      nativeCycleTick (W i) (R i) (w i) j)) = (fun i => cl (Z i)) := by
    funext i
    rw [hw i]
  rw [hf]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact ⟨Z i, rfl⟩
  · intro y hy
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
    rw [← ha]
    have hle : Submodule.span ℚ (Set.range Z) ≤
        (Submodule.span ℚ (Set.range (fun i => cl (Z i)))).comap cl := by
      apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      change cl (Z i) ∈ Submodule.span ℚ (Set.range (fun j => cl (Z j)))
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [hspan] at hle
    exact hle (show a ∈ (⊤ : Submodule ℚ A) by simp)

/-- Starting with the actual algebraic realization of a pair, construct
every tick of the current history and an exact correction at its first tick.
The final current, not just its class, is zero. -/
theorem native_algebraic_terminal_history
    (p : C →ₗ[ℚ] H) (s : A →ₗ[ℚ] C) (d : E →ₗ[ℚ] C)
    (hex : ∀ q : C, p q = 0 → ∃ r : E, d r = q)
    (x : C) (z₁ z₂ : A) (u : ℚ × ℚ)
    (hz : p x = p (s (u.1 • z₁ + u.2 • z₂)))
    (k : ℕ) (hk : 0 < k) :
    ∃ (w : ℚ × ℚ) (v : ℕ → C) (e : ℕ → E),
      v 0 = x ∧
      (∀ j, v (j+1) = v j - s (nativeCycleTick z₁ z₂ w j) - d (e j)) ∧
      v (4*k) = 0 := by
  obtain ⟨w,hw⟩ := native_algebraic_synthesis z₁ z₂ u k hk
  have hp : p (x - s (u.1 • z₁ + u.2 • z₂)) = 0 := by
    rw [map_sub, hz, sub_self]
  obtain ⟨r,hr⟩ := hex _ hp
  let v : ℕ → C := fun n =>
    x - s (∑ j ∈ Finset.range n, nativeCycleTick z₁ z₂ w j) -
      (if n = 0 then 0 else d r)
  let e : ℕ → E := fun j => if j = 0 then r else 0
  refine ⟨w,v,e,?_,?_,?_⟩
  · simp [v]
  · intro j
    cases j with
    | zero => simp [v,e,Finset.sum_range_succ]
    | succ j =>
      simp only [v,e,Nat.succ_ne_zero,if_false,Finset.sum_range_succ,map_add,map_zero]
      abel
  · have hn : 4*k ≠ 0 := by omega
    simp only [v,hn,if_false,hw,hr,sub_self]

theorem native_terminal_from_cycle_surjectivity
    (p : C →ₗ[ℚ] H) (s : A →ₗ[ℚ] C) (d : E →ₗ[ℚ] C)
    (hex : ∀ q : C, p q = 0 → ∃ r : E, d r = q)
    (hs : Function.Surjective (p.comp s)) (x : C) (k : ℕ) (hk : 0 < k) :
    ∃ (z : A) (w : ℚ × ℚ) (v : ℕ → C) (e : ℕ → E),
      v 0 = x ∧
      (∀ j, v (j+1) = v j - s (nativeCycleTick z 0 w j) - d (e j)) ∧
      v (4*k) = 0 := by
  obtain ⟨z,hz⟩ := hs (p x)
  have he : p x = p (s ((1 : ℚ) • z + (0 : ℚ) • (0 : A))) := by
    simpa using hz.symm
  obtain ⟨w,v,e,h₀,hh,ht⟩ :=
    native_algebraic_terminal_history p s d hex x z 0 (1,0) he k hk
  exact ⟨z,w,v,e,h₀,hh,ht⟩

end CycleHistory

section Forward
variable {A B C E H K : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]

/-- Only the forward map on algebraic cycles is used. No algebraic inverse
correspondence is needed to transport a known realization. -/
theorem forward_cycle_surjective (cl : A →ₗ[ℚ] H) (cl' : B →ₗ[ℚ] K)
    (m : A →ₗ[ℚ] B) (L : H →ₗ[ℚ] K)
    (hc : Function.Surjective cl) (hL : Function.Surjective L)
    (h : ∀ a, cl' (m a) = L (cl a)) :
    Function.Surjective cl' := by
  intro b
  obtain ⟨a,ha⟩ := hL b
  obtain ⟨z,hz⟩ := hc a
  exact ⟨m z, by rw [h,hz,ha]⟩

theorem forward_native_terminal_history
    (cl : A →ₗ[ℚ] H) (p : C →ₗ[ℚ] K) (s : B →ₗ[ℚ] C) (d : E →ₗ[ℚ] C)
    (m : A →ₗ[ℚ] B) (L : H →ₗ[ℚ] K)
    (hc : Function.Surjective cl) (hL : Function.Surjective L)
    (h : ∀ a, p (s (m a)) = L (cl a))
    (hex : ∀ q : C, p q = 0 → ∃ r : E, d r = q)
    (x : C) (k : ℕ) (hk : 0 < k) :
    ∃ (z : B) (w : ℚ × ℚ) (v : ℕ → C) (e : ℕ → E),
      v 0 = x ∧
      (∀ j, v (j+1) = v j - s (nativeCycleTick z 0 w j) - d (e j)) ∧
      v (4*k) = 0 := by
  have hs : Function.Surjective (p.comp s) :=
    forward_cycle_surjective cl (p.comp s) m L hc hL h
  exact native_terminal_from_cycle_surjectivity p s d hex hs x k hk

end Forward


section Primitive
variable {A B H K V : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup V] [Module ℚ V]

/-- At degree 2k ≤ n, R is L^(n-2k+1), and J is the known
Lefschetz isomorphism L^(n-2k+2) on the preceding degree.
This is the actual primitive split, using its rational inverse only
to select a cohomology class. -/
theorem lefschetz_primitive_split
    (L : H →ₗ[ℚ] K) (R : K →ₗ[ℚ] V) (J : H ≃ₗ[ℚ] V)
    (hJ : ∀ b : H, R (L b) = J b) (α : K) :
    R (α - L (J.symm (R α))) = 0 ∧
      α = L (J.symm (R α)) + (α - L (J.symm (R α))) := by
  constructor
  · rw [map_sub, hJ, J.apply_symm_apply, sub_self]
  · abel

/-- With the preceding degree realized, surjectivity in this degree is
equivalent to realization of primitive classes. The backward implication
constructs an actual cycle by adding a forward intersection to the
primitive cycle. -/
theorem primitive_cycle_surjectivity_iff
    (cl : A →ₗ[ℚ] H) (cl' : B →ₗ[ℚ] K)
    (m : A →ₗ[ℚ] B) (L : H →ₗ[ℚ] K)
    (R : K →ₗ[ℚ] V) (J : H ≃ₗ[ℚ] V)
    (hJ : ∀ b : H, R (L b) = J b)
    (hc : Function.Surjective cl)
    (h : ∀ a : A, cl' (m a) = L (cl a)) :
    Function.Surjective cl' ↔
      ∀ ρ : K, R ρ = 0 → ∃ z : B, cl' z = ρ := by
  constructor
  · intro hs ρ _
    exact hs ρ
  · intro hp α
    let β := J.symm (R α)
    let ρ := α - L β
    have hh : R ρ = 0 ∧ α = L β + ρ :=
      lefschetz_primitive_split L R J hJ α
    obtain ⟨z,hz⟩ := hc β
    obtain ⟨w,hw⟩ := hp ρ hh.1
    refine ⟨m z + w, ?_⟩
    rw [map_add, h, hz, hw, ← hh.2]

end Primitive

section PrimitiveDegrees
variable (A H V : ℕ → Type*)
  [∀ i, AddCommGroup (A i)] [∀ i, Module ℚ (A i)]
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℚ (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

/-- Induction in codimension, not a succession of fixed dimensions.
The type H i is the independently specified rational Hodge subspace. -/
theorem primitive_degree_induction_iff
    (cl : ∀ i, A i →ₗ[ℚ] H i)
    (m : ∀ i, A i →ₗ[ℚ] A (i+1))
    (L : ∀ i, H i →ₗ[ℚ] H (i+1))
    (R : ∀ i, H (i+1) →ₗ[ℚ] V i)
    (J : ∀ i, H i ≃ₗ[ℚ] V i)
    (n : ℕ)
    (hJ : ∀ i, i < n → ∀ b : H i, R i (L i b) = J i b)
    (hm : ∀ i, i < n → ∀ a : A i, cl (i+1) (m i a) = L i (cl i a))
    (h0 : Function.Surjective (cl 0)) :
    (∀ i, i ≤ n → Function.Surjective (cl i)) ↔
      (∀ i, i < n → ∀ ρ : H (i+1), R i ρ = 0 →
        ∃ z : A (i+1), cl (i+1) z = ρ) := by
  constructor
  · intro hs i hi ρ _
    exact hs (i+1) (by omega) ρ
  · intro hp i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hlt : i < n := by omega
      exact (primitive_cycle_surjectivity_iff (cl i) (cl (i+1))
        (m i) (L i) (R i) (J i) (hJ i hlt)
        (ih (by omega)) (hm i hlt)).2 (hp i hlt)

/-- Combining the primitive induction with the previously proved forward
transport covers every codimension from 0 to dim. The upper maps are
forward intersections, not inverse correspondences.
The right side is the primitive geometric statement; it is not asserted
as an already established fact. -/
theorem all_degrees_primitive_iff
    (cl : ∀ i, A i →ₗ[ℚ] H i)
    (m : ∀ i, A i →ₗ[ℚ] A (i+1))
    (L : ∀ i, H i →ₗ[ℚ] H (i+1))
    (R : ∀ i, H (i+1) →ₗ[ℚ] V i)
    (J : ∀ i, H i ≃ₗ[ℚ] V i)
    (dim : ℕ)
    (hJ : ∀ i, i < dim/2 → ∀ b : H i, R i (L i b) = J i b)
    (hm : ∀ i, i < dim/2 → ∀ a : A i, cl (i+1) (m i a) = L i (cl i a))
    (h0 : Function.Surjective (cl 0))
    (mu : ∀ i, A (dim-i) →ₗ[ℚ] A i)
    (Lu : ∀ i, H (dim-i) →ₗ[ℚ] H i)
    (hu : ∀ i, dim/2 < i → i ≤ dim → Function.Surjective (Lu i))
    (hmu : ∀ i, dim/2 < i → i ≤ dim →
      ∀ a : A (dim-i), cl i (mu i a) = Lu i (cl (dim-i) a)) :
    (∀ i, i ≤ dim → Function.Surjective (cl i)) ↔
      (∀ i, i < dim/2 → ∀ ρ : H (i+1), R i ρ = 0 →
        ∃ z : A (i+1), cl (i+1) z = ρ) := by
  constructor
  · intro hs i hi ρ _
    exact hs (i+1) (by omega) ρ
  · intro hp
    have low := (primitive_degree_induction_iff A H V cl m L R J
      (dim/2) hJ hm h0).2 hp
    intro i hi
    by_cases h : i ≤ dim/2
    · exact low i h
    · have hlt : dim/2 < i := by omega
      have hc : dim-i ≤ dim/2 := by omega
      exact forward_cycle_surjective (cl (dim-i)) (cl i) (mu i)
        (Lu i) (low (dim-i) hc) (hu i hlt hi) (hmu i hlt hi)

end PrimitiveDegrees


section NativeCycleInverse
variable {A H : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [Module ℚ H]

-- The signedLift and inversePartial operations of GenezeII.Algebra,
-- now applied coordinatewise in an arbitrary rational cycle space.
def nativeSignedCycleLift (r : ℕ) (a : ℕ → A) (n : ℕ) : A :=
  a n - (if r ∣ n then (2 : ℚ) • a (n/r) else 0)

def nativeCycleInverse (r : ℕ) (d : ℕ → A) : ℕ → ℕ → A
  | 0, n => d n
  | t+1, n => d n + (if r ∣ n then (2 : ℚ) • nativeCycleInverse r d t (n/r) else 0)

/-- The finite inverse of the native signed lift, in the cycle space itself.
This is the additive module version of GenezeII.finite_inverse. -/
theorem native_cycle_inverse_exact (r : ℕ) (a : ℕ → A) (hr : 1 < r) :
    ∀ t n : ℕ, 0 < n → n ≤ t+1 →
      nativeCycleInverse r (nativeSignedCycleLift r a) t n = a n := by
  intro t
  induction t with
  | zero =>
    intro n hn hnt
    have h1 : n = 1 := by omega
    subst n
    have hd : ¬ r ∣ (1 : ℕ) := by
      intro h
      have he := Nat.dvd_one.mp h
      omega
    simp [nativeCycleInverse,nativeSignedCycleLift,hd]
  | succ t ih =>
    intro n hn hnt
    by_cases hd : r ∣ n
    · have hq : 0 < n/r := Nat.pos_of_ne_zero (fun hz => by
        have he := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at he
        omega)
      have hl := Nat.div_lt_self hn hr
      have hi := ih (n/r) hq (by omega)
      rw [nativeCycleInverse, if_pos hd, hi, nativeSignedCycleLift, if_pos hd]
      abel
    · simp [nativeCycleInverse,nativeSignedCycleLift,hd]

/-- Every finite inverse commutes with the class map. Thus the inverse
can be carried out on actual cycles, before taking their classes. -/
theorem native_cycle_inverse_map (cl : A →ₗ[ℚ] H) (r : ℕ) (z : ℕ → A) :
    ∀ t n : ℕ, cl (nativeCycleInverse r z t n) =
      nativeCycleInverse r (fun i => cl (z i)) t n := by
  intro t
  induction t with
  | zero => intro n; rfl
  | succ t ih =>
    intro n
    by_cases hd : r ∣ n
    · simp [nativeCycleInverse,hd,ih]
    · simp [nativeCycleInverse,hd]

/-- Direct finite synthesis on the same cycle space: given actual cycles
for a signed-lift word, the inverse word supplies the target classes.
The output is an explicit finite combination of those cycles. -/
theorem native_cycle_lift_realization
    (cl : A →ₗ[ℚ] H) (r : ℕ) (a : ℕ → H) (z : ℕ → A)
    (hr : 1 < r)
    (hz : ∀ i, cl (z i) = nativeSignedCycleLift r a i)
    (n : ℕ) (hn : 0 < n) :
    cl (nativeCycleInverse r z n n) = a n := by
  have he : (fun i => cl (z i)) = nativeSignedCycleLift r a := funext hz
  rw [native_cycle_inverse_map, he]
  exact native_cycle_inverse_exact r a hr n n hn (by omega)

end NativeCycleInverse

#print axioms native_cycle_inverse_exact
#print axioms native_cycle_inverse_map
#print axioms native_cycle_lift_realization
#print axioms lefschetz_primitive_split
#print axioms primitive_cycle_surjectivity_iff
#print axioms primitive_degree_induction_iff
#print axioms all_degrees_primitive_iff
#print axioms native_cycle_sum
#print axioms native_cycle_return
#print axioms native_algebraic_synthesis
#print axioms native_component_return
#print axioms native_registered_cycle_image_eq
#print axioms native_algebraic_terminal_history
#print axioms native_terminal_from_cycle_surjectivity
#print axioms forward_cycle_surjective
#print axioms forward_native_terminal_history

end UDG.HodgeAudit
