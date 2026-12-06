import TASA.GenesisClosure

namespace TASA

-- Section I.4: strong divisibility of the universal closing modules.
theorem GC_N_dvd (a b : ℕ) (h : a ∣ b) : MPH_N a ∣ MPH_N b := by
  obtain ⟨k,rfl⟩ := h
  apply (MPH_mod_return_iff _ _).mp
  rw [pow_mul,(MPH_mod_return_iff _ _).mpr (dvd_refl _),one_pow]

theorem GC_N_gcd (a b : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N b)=MPH_N (Nat.gcd a b) := by
  apply Nat.dvd_antisymm
  · apply (MPH_mod_return_iff _ _).mp
    apply pow_gcd_eq_one
    · exact (MPH_mod_return_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    · exact (MPH_mod_return_iff _ _).mpr (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (GC_N_dvd _ _ (Nat.gcd_dvd_left _ _))
      (GC_N_dvd _ _ (Nat.gcd_dvd_right _ _))

-- Section 27.37: the two normalized branches have a fixed recurrence.
theorem GC_odd_two_step (m : ℕ) :
    GC_odd (m+1) = (2*(GC_even (m+1)).1-(GC_odd m).1,
      2*(GC_even (m+1)).2-(GC_odd m).2) := by
  apply Prod.ext <;>
    simp only [GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2] <;> ring

theorem GC_even_two_step (m : ℕ) :
    GC_even (m+1) = (4*(GC_odd m).1-(GC_even m).1,
      4*(GC_odd m).2-(GC_even m).2) := by
  apply Prod.ext <;>
    simp only [GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2] <;> ring

def GC_eta : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-2]
def GC_gram (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (GC_basis a b).transpose*GC_eta*GC_basis a b

theorem GC_gram_entries (a b : ℤ × ℤ) :
    GC_gram a b=!![Q a,GC_bilin a b;GC_bilin a b,Q b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GC_gram,GC_eta,GC_basis,GC_bilin,Q,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ] <;> ring

theorem GC_gram_odd (m : ℕ) :
    GC_gram (GC_odd m) (GC_even (m+1))=!![-1,-2;-2,-2] := by
  rw [GC_gram_entries,GC_odd_norm,GC_even_norm,(GC_adjacent_odd m).2]

theorem GC_gram_even (m : ℕ) :
    GC_gram (GC_even m) (GC_odd m)=!![-2,-2;-2,-1] := by
  rw [GC_gram_entries,GC_even_norm,GC_odd_norm,(GC_adjacent_even m).2]

theorem GC_gram_transport (a b c d : ℤ × ℤ) (hc : GC_det c d= -1) :
    (GC_transition a b c d).transpose*GC_eta*GC_transition a b c d=GC_eta
      ↔ GC_gram a b=GC_gram c d := by
  have hi := GC_inverse c d hc
  have hL : GC_transition a b c d*GC_basis c d=GC_basis a b := by
    rw [GC_transition,mul_assoc,hi.2,mul_one]
  have hconj :
      (GC_basis c d).transpose*
        ((GC_transition a b c d).transpose*GC_eta*GC_transition a b c d)*
          GC_basis c d=GC_gram a b := by
    unfold GC_gram
    rw [← hL,Matrix.transpose_mul]
    noncomm_ring
  constructor
  · intro h
    rw [h] at hconj
    exact hconj.symm
  · intro h
    rw [h] at hconj
    have hh := congrArg (fun M => (GC_inv c d).transpose*M*GC_inv c d) hconj
    have cancel (M : Matrix (Fin 2) (Fin 2) ℤ) :
        (GC_inv c d).transpose*((GC_basis c d).transpose*M*GC_basis c d)*
          GC_inv c d=M := by
      calc
        _ = (GC_basis c d*GC_inv c d).transpose*M*
            (GC_basis c d*GC_inv c d) := by rw [Matrix.transpose_mul]; noncomm_ring
        _ = M := by simp [hi.1]
    unfold GC_gram at hh
    dsimp only at hh
    rw [cancel,cancel] at hh
    exact hh

-- K25: a polynomial identity obstructs an injective intertwiner.
section K25
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem K25_power_intertwines (A : V →ₗ[F] V) (B : W →ₗ[F] W)
    (L : V →ₗ[F] W) (h : ∀ v, L (A v)=B (L v)) (n : ℕ) (v : V) :
    L ((A^[n]) v)=(B^[n]) (L v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h,ih]

theorem K25_no_injective_power_intertwiner
    (A : V →ₗ[F] V) (B : W →ₗ[F] W) (L : V →ₗ[F] W)
    (h : ∀ v, L (A v)=B (L v)) (n : ℕ)
    (hb : ∀ w, (B^[n]) w=0) (ha : ∃ v, (A^[n]) v≠0) :
    ¬ Function.Injective L := by
  intro hi
  obtain ⟨v,hv⟩ := ha
  apply hv
  apply hi
  rw [K25_power_intertwines A B L h n v,hb,map_zero]

end K25

-- K29: a unit cannot be sent to zero by a unital product-preserving map.
theorem K29_unit_nonzero {R S : Type*} [Monoid R] [MonoidWithZero S]
    [Nontrivial S] (f : R →* S) (u v : R) (h : u*v=1) :
    f u≠0 := by
  intro hz
  have he : f u*f v=1 := by rw [← map_mul,h,map_one]
  rw [hz,zero_mul] at he
  exact zero_ne_one he

#print axioms GC_N_gcd
#print axioms GC_odd_two_step
#print axioms GC_even_two_step
#print axioms GC_gram_odd
#print axioms GC_gram_even
#print axioms GC_gram_transport
#print axioms K25_no_injective_power_intertwiner
#print axioms K29_unit_nonzero
end TASA
