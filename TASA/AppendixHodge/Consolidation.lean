import TASA.AppendixHodge.ProjectiveRegisters
import TASA.GenezeII.Spectrum

/-!
Consolidation of the previously derived native return, polynomial register,
and finite history identities. The geometric comparison is documented in
APPENDIX-HODGE.md. No geometric surjectivity is declared here.
-/
namespace UDG.HodgeAudit
open scoped BigOperators

section Return
open TASA.GenezeII

def returnWrite (a b : ℚ) (v : ℚ × ℚ) : ℚ × ℚ :=
  (2*b*v.1 + 2*a*v.2, a*v.1 + 2*b*v.2)

def returnRead (a b : ℚ) (v : ℚ × ℚ) : ℚ × ℚ :=
  (-b*v.1 + a*v.2, a/2*v.1 - b*v.2)

def pairScale (t : ℚ) (v : ℚ × ℚ) : ℚ × ℚ :=
  (t*v.1, t*v.2)

def nativeAction (n : ℕ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((Phase.p n : ℚ)*v.1 + 2*(Phase.q n : ℚ)*v.2,
    (Phase.q n : ℚ)*v.1 + (Phase.p n : ℚ)*v.2)

def nativeReturnDelta (k : ℕ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((nativeAction (4*k) v).1 - v.1, (nativeAction (4*k) v).2 - v.2)

theorem normalized_return_det (a b : ℚ) (h : a^2 - 2*b^2 = 1) :
    (2*b)*(2*b)-(2*a)*a = -2 := by
  linear_combination -2*h

theorem normalized_return_roundtrip (a b : ℚ) (h : a^2 - 2*b^2 = 1)
    (v : ℚ × ℚ) :
    returnRead a b (returnWrite a b v) = v ∧
      returnWrite a b (returnRead a b v) = v := by
  constructor <;> apply Prod.ext <;> simp only [returnRead, returnWrite]
  all_goals first | linear_combination v.1*h | linear_combination v.2*h

theorem native_even_norm (k : ℕ) :
    (Phase.p (2*k) : ℚ)^2 - 2*(Phase.q (2*k) : ℚ)^2 = 1 := by
  have h : Phase.p (2*k)^2 - 2*Phase.q (2*k)^2 = 1 := by
    simpa [pow_mul] using Phase.norm_coordinates (2*k)
  exact_mod_cast h

theorem native_state_positive (n : ℕ) : 0 < Phase.p n ∧ 0 ≤ Phase.q n := by
  induction n with
  | zero => norm_num [Phase.p, Phase.q, Phase.state]
  | succ n ih =>
    rw [Phase.p_step, Phase.q_step]
    omega

theorem native_return_factor (k : ℕ) (v : ℚ × ℚ) :
    nativeReturnDelta k v =
      pairScale (Spectrum.orbitModulus k : ℚ)
        (returnWrite (Phase.p (2*k) : ℚ) (Phase.q (2*k) : ℚ) v) := by
  have h := Phase.pair_add (2*k) (2*k)
  have he : 2*k+2*k=4*k := by omega
  rw [he] at h
  have hp : (Phase.p (4*k) : ℚ) =
      (Phase.p (2*k) : ℚ)*(Phase.p (2*k) : ℚ) +
        2*(Phase.q (2*k) : ℚ)*(Phase.q (2*k) : ℚ) := by exact_mod_cast h.1
  have hq : (Phase.q (4*k) : ℚ) =
      (Phase.q (2*k) : ℚ)*(Phase.p (2*k) : ℚ) +
        (Phase.p (2*k) : ℚ)*(Phase.q (2*k) : ℚ) := by exact_mod_cast h.2
  have hm : (Spectrum.orbitModulus k : ℚ) = 2*(Phase.q (2*k) : ℚ) := by
    exact_mod_cast Spectrum.modulus_coordinates k
  have hn := native_even_norm k
  apply Prod.ext <;> simp only [nativeReturnDelta, nativeAction, pairScale, returnWrite, hp, hq, hm]
  all_goals first | linear_combination v.1*hn | linear_combination v.2*hn

theorem native_return_modulus_nonzero (k : ℕ) (hk : 0 < k) :
    (Spectrum.orbitModulus k : ℚ) ≠ 0 := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < Phase.q n := by
    cases n with
    | zero => omega
    | succ j =>
      rw [Phase.q_step]
      have h := native_state_positive j
      omega
  have hq : (0 : ℚ) < (Phase.q (2*k) : ℚ) := by
    exact_mod_cast hpos (2*k) (by omega)
  have hm : (Spectrum.orbitModulus k : ℚ) = 2*(Phase.q (2*k) : ℚ) := by
    exact_mod_cast Spectrum.modulus_coordinates k
  rw [hm]
  linarith

theorem native_return_surjective (k : ℕ) (hk : 0 < k) :
    Function.Surjective (nativeReturnDelta k) := by
  intro w
  let m : ℚ := Spectrum.orbitModulus k
  let u : ℚ × ℚ := (w.1/m,w.2/m)
  have hm : m ≠ 0 := native_return_modulus_nonzero k hk
  refine ⟨returnRead (Phase.p (2*k) : ℚ) (Phase.q (2*k) : ℚ) u, ?_⟩
  rw [native_return_factor, (normalized_return_roundtrip _ _ (native_even_norm k) u).2]
  change (m*(w.1/m),m*(w.2/m)) = w
  apply Prod.ext <;> dsimp <;> field_simp [hm]

theorem native_return_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (nativeReturnDelta k) := by
  intro v w h
  rw [native_return_factor k v, native_return_factor k w] at h
  have hm := native_return_modulus_nonzero k hk
  have hw : returnWrite (Phase.p (2*k) : ℚ) (Phase.q (2*k) : ℚ) v =
      returnWrite (Phase.p (2*k) : ℚ) (Phase.q (2*k) : ℚ) w := by
    apply Prod.ext
    · exact mul_left_cancel₀ hm (congrArg Prod.fst h)
    · exact mul_left_cancel₀ hm (congrArg Prod.snd h)
  have hread := congrArg (returnRead (Phase.p (2*k) : ℚ) (Phase.q (2*k) : ℚ)) hw
  rw [(normalized_return_roundtrip _ _ (native_even_norm k) v).1,
      (normalized_return_roundtrip _ _ (native_even_norm k) w).1] at hread
  exact hread

theorem native_return_unique (k : ℕ) (hk : 0 < k) (w : ℚ × ℚ) :
    ∃! v, nativeReturnDelta k v = w := by
  obtain ⟨v,hv⟩ := native_return_surjective k hk w
  exact ⟨v,hv,fun y hy => native_return_injective k hk (hy.trans hv.symm)⟩

end Return

section Polynomial
variable {ι : Type u} {σ : Type v} [Fintype σ] {F : Type*} [Field F]

theorem register_polynomial_padding (n d : ℕ) (l : σ → List ι)
    (hl : ∀ i, (l i).length = d) (hD : d ≤ 2^n) (c : σ → F) (a : ι) :
    ∃ w : σ → RegisterIndex ι n, ∀ x : ι → F,
      (∑ i, c i * registerLift x n (w i)) =
        (∑ i, c i * ((l i).map x).prod) * (x a)^(2^n-d) := by
  classical
  have h : ∀ i : σ, ∃ w : RegisterIndex ι n, ∀ x : ι → F,
      registerLift x n w = ((l i).map x).prod * (x a)^(2^n-d) := by
    intro i
    obtain ⟨w,hw⟩ := register_pad_word (F := F) n (l i) (by rw [hl i]; exact hD) a
    exact ⟨w,fun x => by simpa only [hl i] using hw x⟩
  choose w hw using h
  refine ⟨w,?_⟩
  intro x
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hw i x]
  ring

theorem register_polynomial_equation_iff (n d : ℕ) (l : σ → List ι)
    (hl : ∀ i, (l i).length = d) (hD : d ≤ 2^n) (c : σ → F) :
    ∃ w : ι → σ → RegisterIndex ι n, ∀ x : ι → F, (∃ a, x a ≠ 0) →
      ((∀ a, (∑ i, c i * registerLift x n (w a i)) = 0) ↔
        (∑ i, c i * ((l i).map x).prod) = 0) := by
  classical
  choose w hw using fun a : ι => register_polynomial_padding n d l hl hD c a
  refine ⟨w,?_⟩
  intro x hx
  have H := register_padding_iff x (∑ i, c i * ((l i).map x).prod) (2^n-d) hx
  constructor
  · intro h
    apply H.mp
    intro a
    rw [← hw a x]
    exact h a
  · intro h a
    rw [hw a x, h, zero_mul]

end Polynomial

section History
variable {A C E H : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]

theorem finite_history_compensation (s : A →ₗ[ℚ] C) (d : E →ₗ[ℚ] C)
    (v : ℕ → C) (a : ℕ → A) (e : ℕ → E)
    (h : ∀ j, v (j+1) = v j - s (a j) - d (e j)) (N : ℕ) :
    v 0-v N = s (∑ j ∈ Finset.range N, a j) +
      d (∑ j ∈ Finset.range N, e j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add, h N]
    calc
      v 0 - (v N - s (a N) - d (e N)) =
          (v 0-v N) + s (a N) + d (e N) := by abel
      _ = _ := by rw [ih]; abel

theorem finite_history_readout (p : C →ₗ[ℚ] H)
    (s : A →ₗ[ℚ] C) (d : E →ₗ[ℚ] C) (hd : ∀ e, p (d e) = 0)
    (v : ℕ → C) (a : ℕ → A) (e : ℕ → E)
    (h : ∀ j, v (j+1) = v j - s (a j) - d (e j)) (N : ℕ) :
    p (v 0)-p (v N) = p (s (∑ j ∈ Finset.range N, a j)) := by
  calc
    p (v 0)-p (v N) = p (v 0-v N) := (map_sub p _ _).symm
    _ = _ := by
      rw [finite_history_compensation s d v a e h N, map_add, hd, add_zero]

theorem finite_history_terminal_iff (p : C →ₗ[ℚ] H)
    (s : A →ₗ[ℚ] C) (d : E →ₗ[ℚ] C) (hd : ∀ e, p (d e) = 0)
    (v : ℕ → C) (a : ℕ → A) (e : ℕ → E)
    (h : ∀ j, v (j+1) = v j - s (a j) - d (e j)) (N : ℕ) :
    p (v 0) = p (s (∑ j ∈ Finset.range N, a j)) ↔ p (v N) = 0 := by
  have t := finite_history_readout p s d hd v a e h N
  constructor
  · intro he
    rw [← he] at t
    calc
      p (v N) = p (v 0)-(p (v 0)-p (v N)) := by abel
      _ = 0 := by rw [t,sub_self]
  · intro hz
    simpa [hz] using t

theorem component_compensation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℚ) (z : ι → H) (w : H) (j : ι)
    (h : (∑ i, m i • z i) = w) :
    m j • z j = w - ∑ i ∈ Finset.univ.erase j, m i • z i := by
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun i => m i • z i) (Finset.mem_univ j)
  rw [h] at he
  rw [← he]
  abel

end History

#print axioms normalized_return_det
#print axioms normalized_return_roundtrip
#print axioms native_even_norm
#print axioms native_state_positive
#print axioms native_return_factor
#print axioms native_return_modulus_nonzero
#print axioms native_return_surjective
#print axioms native_return_injective
#print axioms native_return_unique
#print axioms register_polynomial_padding
#print axioms register_polynomial_equation_iff
#print axioms finite_history_compensation
#print axioms finite_history_readout
#print axioms finite_history_terminal_iff
#print axioms component_compensation

end UDG.HodgeAudit
