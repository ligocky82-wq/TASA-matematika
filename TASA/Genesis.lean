import TASA.MetaPellHistory

namespace TASA

-- I.1: absence and presence are empty and singleton unit words.
abbrev GWord := List Unit
def Gzero : GWord := []
def Gone : GWord := [()]
def Gword (n : ℕ) : GWord := List.replicate n ()
def Gupdate (U V : GWord) : GWord × GWord :=
  (V ++ (V ++ U), V ++ U)

theorem G_unit_lengths : Gzero.length=0 ∧ Gone.length=1 := by decide

theorem G_count (n : ℕ) : (Gword n).length=n := by simp [Gword]

theorem G_add (a b : GWord) : (a++b).length=a.length+b.length :=
  List.length_append

theorem G_parity (n : ℕ) :
    (∃ k : ℕ, n=2*k) ∨ (∃ k : ℕ, n=2*k+1) := by
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h | h
  · exact Or.inl ⟨n/2, by omega⟩
  · exact Or.inr ⟨n/2, by omega⟩

theorem G_word_step (U V : GWord) :
    ((Gupdate U V).1.length : ℤ)= (U.length : ℤ)+2*(V.length : ℤ) ∧
    ((Gupdate U V).2.length : ℤ)= (U.length : ℤ)+(V.length : ℤ) := by
  simp only [Gupdate,List.length_append,Nat.cast_add]
  constructor <;> ring

theorem G_word_to_T (U V : GWord) :
    (((Gupdate U V).1.length : ℤ),((Gupdate U V).2.length : ℤ)) =
      T ((U.length : ℤ),(V.length : ℤ)) := by
  exact Prod.ext (G_word_step U V).1 (G_word_step U V).2

-- I.1 / 27.13: classify all integral coefficients, not a finite search.
def G_A (c : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1+c*v.2,v.1+v.2)

theorem G_first_activation (c : ℤ) : G_A c (1,0)=(1,1) := by
  simp [G_A]

theorem G_reversible_classification (c : ℤ) :
    Function.Bijective (G_A c) ↔ c=0 ∨ c=2 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.2 (1,0)
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    change v.1+c*v.2=1 at h1
    change v.1+v.2=0 at h2
    have hp : (c-1)*v.2=1 := by nlinarith
    have hd : c-1 ∣ (1 : ℤ) := ⟨v.2,hp.symm⟩
    have hu : c-1=1 ∨ c-1= -1 := by
      have hs : (c-1).natAbs ∣ (1 : ℕ) := by
        obtain ⟨k,hk⟩ := hd
        have h := congrArg Int.natAbs hk
        rw [Int.natAbs_mul] at h
        exact ⟨k.natAbs,h⟩
      have ha := Nat.dvd_one.mp hs
      omega
    omega
  · rintro (rfl | rfl)
    · constructor
      · intro a b h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        change a.1+0*a.2=b.1+0*b.2 at h1
        change a.1+a.2=b.1+b.2 at h2
        apply Prod.ext <;> linarith
      · intro a
        refine ⟨(a.1,a.2-a.1),?_⟩
        apply Prod.ext <;> simp [G_A] <;> ring
    · constructor
      · intro a b h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        change a.1+2*a.2=b.1+2*b.2 at h1
        change a.1+a.2=b.1+b.2 at h2
        apply Prod.ext <;> linarith
      · intro a
        refine ⟨(2*a.2-a.1,a.1-a.2),?_⟩
        apply Prod.ext <;> simp [G_A] <;> ring

theorem G_renewal_unique (c : ℤ)
    (h : ∀ u v : ℤ, (G_A c (u,v)).1=v+(G_A c (u,v)).2) :
    c=2 := by
  have he := h 0 1
  norm_num [G_A] at he
  omega

theorem G_generator_unique (c : ℤ)
    (hb : Function.Bijective (G_A c))
    (hn : ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1) :
    c=2 := by
  rcases (G_reversible_classification c).mp hb with h | h
  · subst c
    obtain ⟨v,hv⟩ := hn
    simp [G_A] at hv
  · exact h

-- I.2: orientation and norm are computed from the generated operator.
theorem G_det_form (x y : ℤ) :
    x*(T (x,y)).2-y*(T (x,y)).1=Q (x,y) := by
  simp only [T,Q]
  ring

theorem G_matrix_det :
    Matrix.det (!![1,2;1,1] : Matrix (Fin 2) (Fin 2) ℤ)= -1 := by
  norm_num [Matrix.det_fin_two]

theorem G_tick_matrix :
    (!![1,2;1,1] : Matrix (Fin 2) (Fin 2) ℤ)^2=MPH_P := by decide

-- I.3: time index is recoverable on the deterministic forward orbit.
theorem G_orbit_positive (n : ℕ) :
    0<(orbit n).1 ∧ 0≤(orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [orbit,T]
    omega

theorem G_orbit_growth (n : ℕ) : (orbit n).2<(orbit (n+1)).2 := by
  have h := (G_orbit_positive n).1
  simp only [orbit,T]
  omega

theorem G_time_injective : Function.Injective orbit := by
  have hm : StrictMono (fun n => (orbit n).2) :=
    strictMono_nat_of_lt_succ G_orbit_growth
  intro a b h
  exact hm.injective (congrArg Prod.snd h)

theorem G_time_unique (n : ℕ) : ∃! k : ℕ, orbit k=orbit n := by
  exact ⟨n,rfl,fun k h => G_time_injective h⟩

theorem G_full_tick (n : ℕ) : orbit (2*n)=pellPair n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2*(n+1)=2*n+1+1 := by omega
    rw [h,orbit,orbit,ih,pellPair]

-- The root orbit reaches the already verified universal closing theorem.
theorem G_calendar_from_root (n : ℕ) (hn : 0<n) :
    orderOf (MPH_modP (Int.gcd ((orbit (2*n)).1-1) (orbit (2*n)).2))=n := by
  rw [G_full_tick]
  exact MPH_exact_order n hn

#print axioms G_word_to_T
#print axioms G_reversible_classification
#print axioms G_generator_unique
#print axioms G_det_form
#print axioms G_time_injective
#print axioms G_full_tick
#print axioms G_calendar_from_root
end TASA
