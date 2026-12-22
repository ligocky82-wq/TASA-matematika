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

#print axioms native_cycle_sum
#print axioms native_cycle_return
#print axioms native_algebraic_synthesis
#print axioms native_algebraic_terminal_history
#print axioms native_terminal_from_cycle_surjectivity
#print axioms forward_cycle_surjective
#print axioms forward_native_terminal_history

end UDG.HodgeAudit
