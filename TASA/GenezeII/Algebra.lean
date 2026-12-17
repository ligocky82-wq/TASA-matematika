import TASA.AppendixYReference
import TASA.GenesisRoot
import Mathlib

/-! TASA Geneze II, G.8–G.10. Native integer operations.
    Baseline: lean-complete f6b37240922ac39023dbc02f49f99e0ac753f118.
    This module extends, rather than replaces, the frozen mathematical sources. -/
open scoped BigOperators
namespace TASA.GenezeII
open TASA.AppendixY

noncomputable section

/- G.8: complementary registers, nested cuts and exact reconstruction. -/
def cut (r n : ℕ) (a : ℤ) : ℤ := if r ∣ n then a else 0
def kept (r n : ℕ) (a : ℤ) : ℤ := a - cut r n a
def signed (r n : ℕ) (a : ℤ) : ℤ := a - 2 * cut r n a

theorem complement_sum (r n : ℕ) (a : ℤ) :
    kept r n a + cut r n a = a := by
  unfold kept
  ring

attribute [-instance] Int.instNormedCommRing in
theorem complement_product (r n : ℕ) (a : ℤ) :
    kept r n a * cut r n a = 0 := by
  by_cases h : r ∣ n <;> simp [kept, cut, h]

theorem signed_difference (r n : ℕ) (a : ℤ) :
    signed r n a = kept r n a - cut r n a := by
  unfold signed kept
  ring

theorem complement_reconstruct (r n : ℕ) (a : ℤ) :
    a + signed r n a = 2 * kept r n a ∧
    a - signed r n a = 2 * cut r n a := by
  constructor
  · unfold signed kept
    ring
  · unfold signed
    ring

attribute [-instance] Int.instNormedCommRing in
theorem signed_square (r n : ℕ) (a : ℤ) (ha : a = 0 ∨ a = 1) :
    signed r n a ^ 2 = a := by
  rcases ha with ha | ha <;> subst a <;>
    by_cases h : r ∣ n <;> norm_num [signed, cut, h]

theorem native_binary (M n : ℕ) : Y_bit n M = 0 ∨ Y_bit n M = 1 := by
  have h := Y_bit_bounds n M
  omega

theorem native_signed_square (M r n : ℕ) :
    signed r n (Y_bit n M) ^ 2 = Y_bit n M :=
  signed_square r n (Y_bit n M) (native_binary M n)

def chain (p n : ℕ) (a : ℤ) (j : ℕ) : ℤ := cut (p^j) n a
def layer (p n : ℕ) (a : ℤ) (j : ℕ) : ℤ := chain p n a j - chain p n a (j+1)

theorem chain_zero (p n : ℕ) (a : ℤ) : chain p n a 0 = a := by
  simp [chain, cut]

theorem chain_nested (p n j : ℕ) (a : ℤ) (ha : a = 0 ∨ a = 1) :
    layer p n a j = 0 ∨ layer p n a j = 1 := by
  by_cases h : p^(j+1) ∣ n
  · have h' : p^j ∣ n := dvd_trans (by rw [pow_succ]; exact dvd_mul_right (p^j) p) h
    simp [layer, chain, cut, h, h']
  · by_cases h' : p^j ∣ n
    · simpa [layer, chain, cut, h, h'] using ha
    · simp [layer, chain, cut, h, h']

attribute [-instance] Int.instNormedCommRing in
theorem chain_history (p n : ℕ) (a : ℤ) (J : ℕ) :
    (∑ j ∈ Finset.range J, layer p n a j) + chain p n a J = a := by
  induction J with
  | zero => simp [chain_zero]
  | succ J ih =>
    rw [Finset.sum_range_succ]
    change (∑ j ∈ Finset.range J, layer p n a j) +
      (chain p n a J - chain p n a (J+1)) + chain p n a (J+1) = a
    linarith only [ih]

theorem signed_layer_step (p n : ℕ) (a : ℤ) (j : ℕ) :
    signed (p^(j+1)) n a - signed (p^j) n a = 2 * layer p n a j := by
  unfold signed layer chain
  ring

/- G.9: actual native prefix counts, signed residual and finite inverse. -/
def liftWord (r : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if r ∣ n then a (n/r) else 0

def signedLift (r : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - 2 * liftWord r a n

-- The bridge to the frozen Pell occupancy, not a second occupancy definition.
theorem native_removed_lift (M r n : ℕ) (hn : 0 < n) (hc : Nat.Coprime r M) :
    cut r n (Y_bit n M) = liftWord r (fun a => Y_bit a M) n := by
  by_cases hd : r ∣ n
  · have he := Nat.div_mul_cancel hd
    have hq : 0 < n/r := Nat.pos_of_ne_zero (fun hz => by
      have hh : n = 0 := by
        calc
          n = n/r*r := he.symm
          _ = 0 := by rw [hz, zero_mul]
      exact (Nat.ne_of_gt hn) hh)
    have hh : Nat.Coprime n M ↔ Nat.Coprime (n/r) M := by
      constructor
      · intro h
        exact h.coprime_dvd_left ⟨r,he.symm⟩
      · intro h
        have h' := (Zoom.coprime_product M (n/r) r).mpr ⟨h.symm,hc.symm⟩
        rw [he] at h'
        exact h'.symm
    rw [cut, if_pos hd, liftWord, if_pos hd, Y_bit_native n M hn,
      Y_bit_native (n/r) M hq]
    change (if Nat.Coprime n M then (1:ℤ) else 0) =
      (if Nat.Coprime (n/r) M then 1 else 0)
    by_cases h : Nat.Coprime n M
    · simp only [if_pos h, if_pos (hh.mp h)]
    · have h' : ¬ Nat.Coprime (n/r) M := fun hq' => h (hh.mpr hq')
      simp only [if_neg h, if_neg h']
  · simp [cut, liftWord, hd]

theorem native_signed_lift (M r n : ℕ) (hn : 0 < n) (hc : Nat.Coprime r M) :
    signed r n (Y_bit n M) = signedLift r (fun a => Y_bit a M) n := by
  unfold signed signedLift
  rw [native_removed_lift M r n hn hc]

theorem lift_prefix (M r X : ℕ) :
    (∑ i ∈ Finset.range X, liftWord r (fun a => Y_bit a M) (i+1)) =
      Y_count M (X/r) := by
  induction X with
  | zero => simp [Y_count]
  | succ X ih =>
    rw [Finset.sum_range_succ, ih, liftWord]
    by_cases hd : r ∣ X+1
    · rw [if_pos hd, Nat.succ_div_of_dvd hd, Zoom.count_succ]
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd, add_zero]

def signedPrefix (M r X : ℕ) : ℤ := Y_count M X - 2 * Y_count M (X/r)

attribute [-instance] Int.instNormedCommRing in
theorem signed_prefix_exact (M r X : ℕ) :
    (∑ i ∈ Finset.range X, signedLift r (fun a => Y_bit a M) (i+1)) =
      signedPrefix M r X := by
  simp only [signedLift, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, lift_prefix]
  rfl

theorem signed_capacity (M r : ℕ) (hr : 0 < r) :
    signedPrefix M r (M*r) = ((r:ℤ)-2)*Reference.capacity M := by
  unfold signedPrefix
  rw [Reference.count_blocks, Nat.mul_div_cancel M hr]
  change (r:ℤ)*Reference.capacity M - 2*Reference.capacity M = _
  ring

theorem native_signed_prefix (M r X : ℕ) (hc : Nat.Coprime r M) :
    (∑ i ∈ Finset.range X, signed r (i+1) (Y_bit (i+1) M)) =
      signedPrefix M r X := by
  calc
    _ = ∑ i ∈ Finset.range X, signedLift r (fun a => Y_bit a M) (i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact native_signed_lift M r (i+1) (by omega) hc
    _ = _ := signed_prefix_exact M r X

def signedResidue (M r X : ℕ) : ℤ :=
  ((M*r : ℕ):ℤ)*signedPrefix M r X - ((r:ℤ)-2)*Reference.capacity M*(X:ℤ)

theorem signed_residue_transport (M r X : ℕ) :
    signedResidue M r X =
      (r:ℤ)*Reference.residue M X - 2*(r:ℤ)*Reference.residue M (X/r) +
        2*Reference.capacity M*((X%r:ℕ):ℤ) := by
  have hx : (X:ℤ)=(r:ℤ)*((X/r:ℕ):ℤ)+((X%r:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod X r).symm
  unfold signedResidue signedPrefix Reference.residue Y_res
  push_cast only [Nat.cast_mul]
  linear_combination 2*Reference.capacity M*hx

attribute [-instance] Int.instNormedCommRing in
theorem signed_capacity_dyadic (M : ℕ) : signedPrefix M 2 (M*2) = 0 := by
  rw [signed_capacity M 2 (by decide)]
  norm_num

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem signed_capacity_zero_iff (M r : ℕ) (hr : 0 < r)
    (hc : Reference.capacity M ≠ 0) :
    signedPrefix M r (M*r) = 0 ↔ r = 2 := by
  rw [signed_capacity M r hr, mul_eq_zero]
  constructor
  · intro h
    have he := h.resolve_right hc
    omega
  · intro h
    subst r
    left
    norm_num

attribute [-instance] Int.instNormedCommRing in
theorem signedLift_injective (r : ℕ) (hr : 1 < r) :
    Function.Injective (signedLift r) := by
  intro f g heq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun heq n
    by_cases hz : n = 0
    · subst n
      simp only [signedLift,liftWord,dvd_zero,if_true,Nat.zero_div] at he
      linarith only [he]
    · by_cases hd : r ∣ n
      · have hl : n/r < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hr
        have hfg := ih (n/r) hl
        simp only [signedLift,liftWord,if_pos hd] at he
        rw [hfg] at he
        linarith only [he]
      · simpa [signedLift,liftWord,hd] using he

-- Bounded inverse: every positive address is recovered by depth n-1 at latest.
def inversePartial (r : ℕ) (d : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => d n
  | t+1, n => d n + 2 * liftWord r (inversePartial r d t) n

attribute [-instance] Int.instNormedCommRing in
theorem finite_inverse (r : ℕ) (a : ℕ → ℤ) (hr : 1 < r) :
    ∀ t n : ℕ, 0 < n → n ≤ t+1 → inversePartial r (signedLift r a) t n = a n := by
  intro t
  induction t with
  | zero =>
    intro n hn hnt
    have h1 : n = 1 := by omega
    subst n
    have hd : ¬ r ∣ (1:ℕ) := by
      intro h
      have he := Nat.dvd_one.mp h
      omega
    simp [inversePartial,signedLift,liftWord,hd]
  | succ t ih =>
    intro n hn hnt
    by_cases hd : r ∣ n
    · have hq : 0 < n/r := Nat.pos_of_ne_zero (fun hz => by
        have he := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at he
        omega)
      have hl := Nat.div_lt_self hn hr
      have hi := ih (n/r) hq (by omega)
      rw [inversePartial]
      change signedLift r a n + 2 * liftWord r (inversePartial r (signedLift r a) t) n = a n
      rw [liftWord, if_pos hd, hi, signedLift, liftWord, if_pos hd]
      ring
    · simp [inversePartial,signedLift,liftWord,hd]

def unitWord (n : ℕ) : ℤ := if n=1 then 1 else 0

attribute [-instance] Int.instNormedCommRing in
theorem zoom_is_not_iteration :
    signedLift 4 unitWord ≠ signedLift 2 (signedLift 2 unitWord) := by
  intro h
  have he := congrFun h 2
  norm_num [signedLift,liftWord,unitWord] at he

/- G.10: sum/difference, reversible closure and the original Pell step. -/
abbrev Pair := ℤ × ℤ

def H (w : Pair) : Pair := (w.1+w.2,w.1-w.2)
def U (w : Pair) : Pair := (2*w.1+w.2,w.1)
def Uinv (w : Pair) : Pair := (w.2,w.1-2*w.2)
def B (v : Pair) : Pair := (v.1+v.2,v.2)
def Binv (w : Pair) : Pair := (w.1-w.2,w.2)
def QH (w : Pair) : ℤ := w.1^2-2*w.1*w.2-w.2^2
def det (w v : Pair) : ℤ := w.1*v.2-w.2*v.1

theorem H_square (w : Pair) : H (H w) = (2*w.1,2*w.2) := by
  apply Prod.ext <;> simp [H] <;> ring

theorem H_image_parity (w : Pair) : (∃ v : Pair, H v = w) ↔ 2 ∣ w.1-w.2 := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v.2,?_⟩
    simp [H]
    ring
  · rintro ⟨d,hd⟩
    refine ⟨(w.2+d,d),?_⟩
    apply Prod.ext <;> simp [H]
    omega

theorem U_from_sum_difference (w : Pair) :
    U w = (w.1+(H w).1,w.2+(H w).2) := by
  apply Prod.ext <;> simp [U,H]
  ring

theorem U_left_inverse (w : Pair) : Uinv (U w) = w := by
  apply Prod.ext <;> simp [U,Uinv]

theorem U_right_inverse (w : Pair) : U (Uinv w) = w := by
  apply Prod.ext <;> simp [U,Uinv]

theorem basis_inverse (v : Pair) : Binv (B v) = v := by
  apply Prod.ext <;> simp [B,Binv]

theorem basis_inverse_other (w : Pair) : B (Binv w) = w := by
  apply Prod.ext <;> simp [B,Binv]

-- Uses the original operator, not a newly postulated Pell map.
theorem pell_intertwining (v : Pair) : U (B v) = B (GenesisRoot.step v) := by
  apply Prod.ext <;> simp [U,B,GenesisRoot.step,GenesisRoot.G_A]
  ring

theorem norm_intertwining (v : Pair) : QH (B v) = GenesisRoot.phase v := by
  rw [GenesisRoot.phase_explicit]
  simp [QH,B]
  ring

theorem determinant_form (w : Pair) : det w (U w) = QH w := by
  simp [det,U,QH]
  ring

theorem orientation_flip (w : Pair) : QH (U w) = -QH w := by
  simp [QH,U]
  ring

attribute [-instance] Int.instNormedCommRing in
theorem full_return (w : Pair) : QH (U (U w)) = QH w := by
  rw [orientation_flip,orientation_flip,neg_neg]

-- Determinant of I+cH; among nonnegative c only c=1 is nontrivial and unimodular.
theorem sum_difference_det (c : ℤ) : (1+c)*(1-c)-c*c = 1-2*c^2 := by ring

attribute [-instance] Int.instNormedCommRing in
theorem unimodular_classification (c : ℤ) :
    (1-2*c^2 = 1 ∨ 1-2*c^2 = -1) ↔ (c = -1 ∨ c = 0 ∨ c = 1) := by
  constructor
  · intro h
    have hb : c^2 ≤ 1 := by rcases h with h | h <;> nlinarith only [h]
    have hlow : -1 ≤ c := by
      by_contra hn
      have h1 : 0 ≤ -c-2 := by omega
      have h2 : 0 ≤ -c+2 := by omega
      nlinarith only [hb,mul_nonneg h1 h2]
    have hhigh : c ≤ 1 := by
      by_contra hn
      have h1 : 0 ≤ c-2 := by omega
      have h2 : 0 ≤ c+2 := by omega
      nlinarith only [hb,mul_nonneg h1 h2]
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem unique_nonnegative_step (c : ℤ) (hc : 0 < c) :
    ((1+c)*(1-c)-c*c = 1 ∨ (1+c)*(1-c)-c*c = -1) ↔ c = 1 := by
  rw [sum_difference_det, unimodular_classification]
  omega

def capState (C r : ℤ) : Pair := (C*(r-1),C)

theorem genealogy_defect (p r C : ℤ) :
    ((U (capState C r)).1-(capState C (p*r)).1,
     (U (capState C r)).2-(capState C (p*r)).2) =
      (C*(2-p)*r,C*(r-2)) := by
  apply Prod.ext <;> simp [U,capState] <;> ring

-- The raw capacity pair is NOT in general the next Pell state.
attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem capacity_pell_intersection (p r C : ℤ) (hC : 0 < C) :
    U (capState C r) = capState C (p*r) ↔ p = 2 ∧ r = 2 := by
  constructor
  · intro h
    have he := genealogy_defect p r C
    rw [h] at he
    simp only [sub_self] at he
    have h2 : 0 = C*(r-2) := congrArg Prod.snd he
    have hz : C*(r-2)=0 := h2.symm
    have hr : r-2=0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hC)
    have hr2 : r=2 := by omega
    have h1 : 0 = C*(2-p)*r := congrArg Prod.fst he
    rw [hr2] at h1
    have hz1 : C*(2-p)*2=0 := h1.symm
    have hz2 : C*(2-p)=0 := (mul_eq_zero.mp hz1).resolve_right (by norm_num)
    have hp : 2-p=0 := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hC)
    exact ⟨by omega,hr2⟩
  · rintro ⟨rfl,rfl⟩
    apply Prod.ext <;> simp [U,capState]
    ring

-- Joint certificate of the established bridges, with explicit domains.
theorem algebra_core (M r n X : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hc : Nat.Coprime r M) (v : Pair) :
    signed r n (Y_bit n M)^2 = Y_bit n M ∧
    signed r n (Y_bit n M) = signedLift r (fun a => Y_bit a M) n ∧
    signedPrefix M r (M*r) = ((r:ℤ)-2)*Reference.capacity M ∧
    signedResidue M r X =
      (r:ℤ)*Reference.residue M X - 2*(r:ℤ)*Reference.residue M (X/r) +
        2*Reference.capacity M*((X%r:ℕ):ℤ) ∧
    U (B v) = B (GenesisRoot.step v) ∧ QH (B v) = GenesisRoot.phase v :=
  ⟨native_signed_square M r n, native_signed_lift M r n hn hc,
    signed_capacity M r hr, signed_residue_transport M r X,
    pell_intertwining v, norm_intertwining v⟩

end
end TASA.GenezeII

#print axioms TASA.GenezeII.complement_sum
#print axioms TASA.GenezeII.complement_product
#print axioms TASA.GenezeII.signed_difference
#print axioms TASA.GenezeII.complement_reconstruct
#print axioms TASA.GenezeII.signed_square
#print axioms TASA.GenezeII.native_binary
#print axioms TASA.GenezeII.native_signed_square
#print axioms TASA.GenezeII.chain_zero
#print axioms TASA.GenezeII.chain_nested
#print axioms TASA.GenezeII.chain_history
#print axioms TASA.GenezeII.signed_layer_step
#print axioms TASA.GenezeII.native_removed_lift
#print axioms TASA.GenezeII.native_signed_lift
#print axioms TASA.GenezeII.lift_prefix
#print axioms TASA.GenezeII.signed_prefix_exact
#print axioms TASA.GenezeII.signed_capacity
#print axioms TASA.GenezeII.native_signed_prefix
#print axioms TASA.GenezeII.signed_residue_transport
#print axioms TASA.GenezeII.signed_capacity_dyadic
#print axioms TASA.GenezeII.signed_capacity_zero_iff
#print axioms TASA.GenezeII.signedLift_injective
#print axioms TASA.GenezeII.finite_inverse
#print axioms TASA.GenezeII.zoom_is_not_iteration
#print axioms TASA.GenezeII.H_square
#print axioms TASA.GenezeII.H_image_parity
#print axioms TASA.GenezeII.U_from_sum_difference
#print axioms TASA.GenezeII.U_left_inverse
#print axioms TASA.GenezeII.U_right_inverse
#print axioms TASA.GenezeII.basis_inverse
#print axioms TASA.GenezeII.basis_inverse_other
#print axioms TASA.GenezeII.pell_intertwining
#print axioms TASA.GenezeII.norm_intertwining
#print axioms TASA.GenezeII.determinant_form
#print axioms TASA.GenezeII.orientation_flip
#print axioms TASA.GenezeII.full_return
#print axioms TASA.GenezeII.sum_difference_det
#print axioms TASA.GenezeII.unimodular_classification
#print axioms TASA.GenezeII.unique_nonnegative_step
#print axioms TASA.GenezeII.genealogy_defect
#print axioms TASA.GenezeII.capacity_pell_intersection
#print axioms TASA.GenezeII.algebra_core
