import TASA
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace TASA62Extensions
open TASA
open Polynomial
open scoped Polynomial

section W0
variable {F : Type*} [Field F]

-- IV.1: complete rank formula from the frozen kernel theorem.
theorem W0_rank (m : ℕ) [NeZero m] :
    Module.finrank F (LinearMap.range (centralLinear (F := F) m)) =
      m-Nat.gcd 2 m := by
  have h := LinearMap.finrank_range_add_finrank_ker (centralLinear (F := F) m)
  rw [W0_dimension_gcd, Module.finrank_fintype_fun_eq_card, ZMod.card] at h
  omega

-- A cyclic readout after k steps, using the forward orientation.
def cycleInsert (m : ℕ) (x : F) (j : ZMod m) : F :=
  if j=0 then x else 0

def cycleShift (m : ℕ) (f : ZMod m → F) (j : ZMod m) : F :=
  f (j-1)

omit [Field F] in
theorem cycleShift_iterate (m k : ℕ) (f : ZMod m → F) (j : ZMod m) :
    ((cycleShift m)^[k]) f j=f (j-(k : ZMod m)) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((cycleShift m)^[k]) f (j-1)=_
    rw [ih]
    congr 1
    push_cast
    ring

theorem W0_delayed_return (m k : ℕ) [NeZero m] (hk : 0 < k) (hm : k < m)
    (x : F) : ((cycleShift m)^[k]) (cycleInsert m x) 0=0 := by
  rw [cycleShift_iterate]
  have hcast : (k : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hm] at hv
    omega
  simp [cycleInsert,hcast]

theorem W0_exact_return (m : ℕ) [NeZero m] (x : F) :
    ((cycleShift m)^[m]) (cycleInsert m x) 0=x := by
  rw [cycleShift_iterate]
  simp [cycleInsert]

end W0

-- IV.1: twelve-state factor onto the three-state register.
section Factor
variable {F : Type*} [Field F]

def factor12 (f : ZMod 12 → F) (j : ZMod 3) : F :=
  f (j.val : ZMod 12)+f ((j.val+3 : ℕ) : ZMod 12)+
    f ((j.val+6 : ℕ) : ZMod 12)+f ((j.val+9 : ℕ) : ZMod 12)

def section12 (f : ZMod 3 → F) (j : ZMod 12) : F :=
  f (j.val : ZMod 3)/4

-- Separate finite index computation from field arithmetic.
private theorem threeCases (j : ZMod 3) : j=0 ∨ j=1 ∨ j=2 := by
  revert j
  decide

private theorem factorIndex (j : ZMod 3) (k : ℕ) (hk : k < 4) :
    ((((j.val+3*k : ℕ) : ZMod 12).val : ℕ) : ZMod 3)=j := by
  have hj := ZMod.val_lt j
  rw [ZMod.val_natCast_of_lt (by omega : j.val+3*k < 12)]
  rcases threeCases j with rfl | rfl | rfl
  all_goals
    have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl <;> decide

theorem W0_factor_section (h4 : (4 : F) ≠ 0) (f : ZMod 3 → F) :
    factor12 (section12 f)=f := by
  funext j
  have h0 := factorIndex j 0 (by decide)
  have h1 := factorIndex j 1 (by decide)
  have h2 := factorIndex j 2 (by decide)
  have h3 := factorIndex j 3 (by decide)
  norm_num at h0 h1 h2 h3
  unfold factor12 section12
  rw [h0,h1,h2,h3]
  field_simp
  <;> ring

theorem W0_factor_shift (f : ZMod 12 → F) :
    factor12 (cycleShift 12 f)=cycleShift 3 (factor12 f) := by
  funext j
  rcases threeCases j with rfl | rfl | rfl
  · have h : (0 : ZMod 3)-1=2 := by decide
    unfold cycleShift
    change factor12 (fun k => f (k-1)) 0 = factor12 f (0-1)
    rw [h]
    unfold factor12
    change f (0-1) + f (3-1) + f (6-1) + f (9-1) =
      f 2 + f 5 + f 8 + f 11
    have h0 : (0 : ZMod 12)-1=11 := by decide
    have h1 : (3 : ZMod 12)-1=2 := by decide
    have h2 : (6 : ZMod 12)-1=5 := by decide
    have h3 : (9 : ZMod 12)-1=8 := by decide
    rw [h0,h1,h2,h3]
    ring
  · have h : (1 : ZMod 3)-1=0 := by decide
    unfold cycleShift
    change factor12 (fun k => f (k-1)) 1 = factor12 f (1-1)
    rw [h]
    unfold factor12
    change f (1-1) + f (4-1) + f (7-1) + f (10-1) =
      f 0 + f 3 + f 6 + f 9
    have h0 : (1 : ZMod 12)-1=0 := by decide
    have h1 : (4 : ZMod 12)-1=3 := by decide
    have h2 : (7 : ZMod 12)-1=6 := by decide
    have h3 : (10 : ZMod 12)-1=9 := by decide
    rw [h0,h1,h2,h3]
  · have h : (2 : ZMod 3)-1=1 := by decide
    unfold cycleShift
    change factor12 (fun k => f (k-1)) 2 = factor12 f (2-1)
    rw [h]
    unfold factor12
    change f (2-1) + f (5-1) + f (8-1) + f (11-1) =
      f 1 + f 4 + f 7 + f 10
    have h0 : (2 : ZMod 12)-1=1 := by decide
    have h1 : (5 : ZMod 12)-1=4 := by decide
    have h2 : (8 : ZMod 12)-1=7 := by decide
    have h3 : (11 : ZMod 12)-1=10 := by decide
    rw [h0,h1,h2,h3]

theorem W0_factor_constant :
    factor12 (fun _ => (1 : F))=fun _ => 4 := by
  funext j
  norm_num [factor12]

theorem W0_factor_alternating :
    factor12 (fun j => (-1 : F)^j.val)=fun _ => 0 := by
  funext j
  rcases threeCases j with rfl | rfl | rfl
  · change (-1 : F)^0+(-1)^3+(-1)^6+(-1)^9=0
    ring
  · change (-1 : F)^1+(-1)^4+(-1)^7+(-1)^10=0
    ring
  · change (-1 : F)^2+(-1)^5+(-1)^8+(-1)^11=0
    ring

end Factor

section W1
variable {F : Type*} [Field F]

-- IV.2: uniqueness below degree 2m, using the frozen joint kernel.
theorem W1_joint_unique {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (f g : F[X])
    (hf : f.degree < (2*m : ℕ)) (hg : g.degree < (2*m : ℕ))
    (hv : sampleMap nodes f=sampleMap nodes g)
    (hd : sampleMap nodes f.derivative=sampleMap nodes g.derivative) : f=g := by
  have hz : sampleMap nodes (f-g)=0 := by
    funext j
    have h := congrFun hv j
    change f.eval (nodes j)=g.eval (nodes j) at h
    simp [sampleMap,h]
  have hdz : sampleMap nodes (f-g).derivative=0 := by
    funext j
    have h := congrFun hd j
    change f.derivative.eval (nodes j)=g.derivative.eval (nodes j) at h
    simp [sampleMap,Polynomial.derivative_sub,h]
  have hdiv := (W1_joint_kernel nodes hi (f-g)).mp ⟨hz,hdz⟩
  apply sub_eq_zero.mp
  by_contra hn
  have hle := Polynomial.degree_le_of_dvd hdiv hn
  have hpow : ((nodal nodes)^2).degree = ((2*m : ℕ) : WithBot ℕ) := by
    rw [pow_two,Polynomial.degree_mul,W1_nodal_degree]
    exact_mod_cast (show m+m=2*m by omega)
  rw [hpow] at hle
  exact (not_lt_of_ge hle) ((Polynomial.degree_sub_le f g).trans_lt (max_lt hf hg))

theorem W1_joint_exists_unique {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (a b : Fin m → F) :
    ∃! f : F[X], f.degree < (2*m : ℕ) ∧
      sampleMap nodes f=a ∧ sampleMap nodes f.derivative=b := by
  refine ⟨jointInsert nodes a b, ⟨W1_joint_insert_degree nodes hi a b,
    W1_joint_insert_values nodes hi a b,W1_joint_insert_derivatives nodes hi a b⟩,?_⟩
  intro f hf
  exact W1_joint_unique nodes hi f _ hf.1 (W1_joint_insert_degree nodes hi a b)
    (hf.2.1.trans (W1_joint_insert_values nodes hi a b).symm)
    (hf.2.2.trans (W1_joint_insert_derivatives nodes hi a b).symm)

-- Every selected difference rule is realized on the same polynomial carrier.
noncomputable def ruleSection {m : ℕ} (nodes : Fin m → F)
    (L : (Fin m → F) → (Fin m → F)) (a : Fin m → F) : F[X] :=
  jointInsert nodes a (L a)

theorem W1_rule_section {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes) (L : (Fin m → F) → (Fin m → F)) :
    ∀ a, sampleMap nodes (ruleSection nodes L a)=a ∧
      sampleMap nodes (ruleSection nodes L a).derivative=L a ∧
      (ruleSection nodes L a).degree < (2*m : ℕ) := by
  intro a
  exact ⟨W1_joint_insert_values nodes hi a (L a),
    W1_joint_insert_derivatives nodes hi a (L a),
    W1_joint_insert_degree nodes hi a (L a)⟩

-- IV.2.3, final manuscript: the section is linear when the rule is linear.
noncomputable def W1_linearSection {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes)
    (L : (Fin m → F) →ₗ[F] (Fin m → F)) : (Fin m → F) →ₗ[F] F[X] where
  toFun := ruleSection nodes L
  map_add' a b := by
    obtain ⟨ha,had,hadeg⟩ := W1_rule_section nodes hi L a
    obtain ⟨hb,hbd,hbdeg⟩ := W1_rule_section nodes hi L b
    obtain ⟨hab,habd,habdeg⟩ := W1_rule_section nodes hi L (a+b)
    apply W1_joint_unique nodes hi _ _ habdeg
      ((Polynomial.degree_add_le _ _).trans_lt (max_lt hadeg hbdeg))
    · funext j
      have h1 := congrFun ha j
      have h2 := congrFun hb j
      have h3 := congrFun hab j
      change (ruleSection nodes L a).eval (nodes j)=a j at h1
      change (ruleSection nodes L b).eval (nodes j)=b j at h2
      change (ruleSection nodes L (a+b)).eval (nodes j)=(a+b) j at h3
      simp only [sampleMap,Polynomial.eval_add,h1,h2,h3,Pi.add_apply]
    · funext j
      have h1 := congrFun had j
      have h2 := congrFun hbd j
      have h3 := congrFun habd j
      change (ruleSection nodes L a).derivative.eval (nodes j)=L a j at h1
      change (ruleSection nodes L b).derivative.eval (nodes j)=L b j at h2
      change (ruleSection nodes L (a+b)).derivative.eval (nodes j)=L (a+b) j at h3
      simp only [sampleMap,Polynomial.derivative_add,Polynomial.eval_add,h1,h2,h3,
        map_add,Pi.add_apply]
  map_smul' c a := by
    obtain ⟨ha,had,hadeg⟩ := W1_rule_section nodes hi L a
    obtain ⟨hca,hcad,hcadeg⟩ := W1_rule_section nodes hi L (c • a)
    apply W1_joint_unique nodes hi _ _ hcadeg
      ((Polynomial.degree_smul_le c _).trans_lt hadeg)
    · funext j
      have h1 := congrFun ha j
      have h2 := congrFun hca j
      change (ruleSection nodes L a).eval (nodes j)=a j at h1
      change (ruleSection nodes L (c • a)).eval (nodes j)=(c • a) j at h2
      simp [sampleMap,Polynomial.eval_smul,h1,h2]
    · funext j
      have h1 := congrFun had j
      have h2 := congrFun hcad j
      change (ruleSection nodes L a).derivative.eval (nodes j)=L a j at h1
      change (ruleSection nodes L (c • a)).derivative.eval (nodes j)=L (c • a) j at h2
      simp [sampleMap,Polynomial.derivative_smul,Polynomial.eval_smul,h1,h2]

theorem W1_linearSection_spec {m : ℕ} (nodes : Fin m → F)
    (hi : Function.Injective nodes)
    (L : (Fin m → F) →ₗ[F] (Fin m → F)) (a : Fin m → F) :
    sampleMap nodes (W1_linearSection nodes hi L a)=a ∧
    sampleMap nodes (W1_linearSection nodes hi L a).derivative=L a ∧
    (W1_linearSection nodes hi L a).degree < (2*m : ℕ) :=
  W1_rule_section nodes hi L a

end W1

#print axioms W0_rank
#print axioms W0_factor_section
#print axioms W0_factor_shift
#print axioms W0_factor_constant
#print axioms W0_factor_alternating
#print axioms cycleShift_iterate
#print axioms W0_delayed_return
#print axioms W0_exact_return
#print axioms W1_joint_unique
#print axioms W1_joint_exists_unique
#print axioms W1_rule_section
#print axioms W1_linearSection
#print axioms W1_linearSection_spec

end TASA62Extensions
