import Mathlib

/-!
Independent root of the TASA construction.
No TASA module is imported. Theorems distinguish an initial datum from
the explicit admissibility conditions: additive accumulation, first
activation, full integral reversibility and nonconstant renewal.
-/
namespace TASA.GenesisRoot

abbrev GWord := List Unit
def Gzero : GWord := []
def Gone : GWord := [()]
def Gword (n : ℕ) : GWord := List.replicate n ()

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


theorem parity_unique (n : ℤ) :
    ∃! k : ℤ, n = 2*k ∨ n = 2*k+1 := by
  refine ⟨n/2, ?_, ?_⟩
  · omega
  · intro y hy
    omega

theorem sum_collision :
    (1 : ℤ) + 2 = 2 + 1 ∧
      ((1,2) : ℤ × ℤ) ≠ (2,1) := by decide

def scalarRead (a b : ℤ) (v : ℤ × ℤ) : ℤ :=
  a*v.1+b*v.2

theorem scalar_read_not_injective (a b : ℤ) :
    ¬ Function.Injective (scalarRead a b) := by
  intro hi
  by_cases ha : a = 0
  · have hh : scalarRead a b (1,0) = scalarRead a b (0,0) := by
      simp [scalarRead,ha]
    have he := congrArg Prod.fst (hi hh)
    norm_num at he
  · have hh : scalarRead a b (b,-a) = scalarRead a b (0,0) := by
      simp only [scalarRead]
      ring
    have he := congrArg Prod.snd (hi hh)
    simp at he
    exact ha he

-- Every additive readout into one integer is of the preceding form.
theorem additive_read_coordinates (f : (ℤ × ℤ) →+ ℤ) (x y : ℤ) :
    f (x,y) = x*f (1,0)+y*f (0,1) := by
  have hv : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by
    apply Prod.ext <;> simp
  calc
    f (x,y) = f (x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ)) :=
      congrArg f hv
    _ = x • f (1,0) + y • f (0,1) := by rw [map_add, map_zsmul, map_zsmul]
    _ = _ := by simp [zsmul_eq_mul]

theorem additive_read_not_injective (f : (ℤ × ℤ) →+ ℤ) :
    ¬ Function.Injective f := by
  have he : (fun v : ℤ × ℤ => f v) = scalarRead (f (1,0)) (f (0,1)) := by
    funext v
    rcases v with ⟨x,y⟩
    simpa [scalarRead, mul_comm] using additive_read_coordinates f x y
  intro hi
  apply scalar_read_not_injective (f (1,0)) (f (0,1))
  rw [← he]
  exact hi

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
        apply Prod.ext <;> simp [G_A]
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


-- The candidate is selected by the classification, without assuming phase.
def step (v : ℤ × ℤ) : ℤ × ℤ := G_A 2 v

theorem step_bijective : Function.Bijective step :=
  (G_reversible_classification 2).2 (Or.inr rfl)

theorem step_renewal : ∀ u v : ℤ, (step (u,v)).1 = v+(step (u,v)).2 := by
  intro u v
  simp only [step,G_A]
  ring

theorem unique_admissible :
    ∃! c : ℤ, Function.Bijective (G_A c) ∧
      (∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1) := by
  refine ⟨2, ⟨(G_reversible_classification 2).2 (Or.inr rfl), ?_⟩, ?_⟩
  · exact ⟨(0,1), by decide⟩
  · intro c hc
    exact G_generator_unique c hc.1 hc.2

-- Mere injectivity does not force the canonical step.
theorem injective_not_surjective_example :
    Function.Injective (G_A 3) ∧ ¬ Function.Surjective (G_A 3) := by
  constructor
  · intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a.1+3*a.2=b.1+3*b.2 at h1
    change a.1+a.2=b.1+b.2 at h2
    apply Prod.ext <;> linarith
  · intro hs
    obtain ⟨v,hv⟩ := hs (1,0)
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    change v.1+3*v.2=1 at h1
    change v.1+v.2=0 at h2
    omega

-- Classify arbitrary additive updates before specifying the word renewal.
-- Accumulation and the first activation determine the coordinate family.
theorem additive_update_coordinates
    (f : (ℤ × ℤ) →+ (ℤ × ℤ))
    (hfirst : f (1,0) = (1,1))
    (hacc : ∀ v : ℤ × ℤ, (f v).2 = v.1+v.2) :
    (fun v => f v) = G_A (f (0,1)).1 := by
  funext v
  rcases v with ⟨x,y⟩
  have hv : ((x,y) : ℤ × ℤ) =
      x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by
    apply Prod.ext <;> simp
  have hcoords : f (x,y) = x • f (1,0) + y • f (0,1) := by
    calc
      f (x,y) = f (x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ)) :=
        congrArg f hv
      _ = _ := by rw [map_add, map_zsmul, map_zsmul]
  apply Prod.ext
  · have hh := congrArg Prod.fst hcoords
    rw [hfirst] at hh
    change (f (x,y)).1 = x + (f (0,1)).1*y
    simpa [zsmul_eq_mul, mul_comm] using hh
  · exact hacc (x,y)

theorem additive_update_unique
    (f : (ℤ × ℤ) →+ (ℤ × ℤ))
    (hfirst : f (1,0) = (1,1))
    (hacc : ∀ v : ℤ × ℤ, (f v).2 = v.1+v.2)
    (hb : Function.Bijective f)
    (hn : ∃ v : ℤ × ℤ, (f v).1 ≠ v.1) :
    (fun v => f v) = step := by
  have hf := additive_update_coordinates f hfirst hacc
  have hb' : Function.Bijective (G_A (f (0,1)).1) := by
    rw [← hf]
    exact hb
  have hn' : ∃ v : ℤ × ℤ, (G_A (f (0,1)).1 v).1 ≠ v.1 := by
    rw [← hf]
    exact hn
  have hc := G_generator_unique (f (0,1)).1 hb' hn'
  rw [hc] at hf
  exact hf

-- Word-level realization of the now classified canonical update.
def Gupdate (U V : GWord) : GWord × GWord :=
  (V ++ (V ++ U), V ++ U)


theorem G_word_step (U V : GWord) :
    ((Gupdate U V).1.length : ℤ)= (U.length : ℤ)+2*(V.length : ℤ) ∧
    ((Gupdate U V).2.length : ℤ)= (U.length : ℤ)+(V.length : ℤ) := by
  simp only [Gupdate,List.length_append,Nat.cast_add]
  constructor <;> ring

theorem word_to_step (U V : GWord) :
    (((Gupdate U V).1.length : ℤ),((Gupdate U V).2.length : ℤ)) =
      step ((U.length : ℤ),(V.length : ℤ)) := by
  exact Prod.ext (G_word_step U V).1 (G_word_step U V).2

def det2 (v w : ℤ × ℤ) : ℤ := v.1*w.2-v.2*w.1

def lin (a b c d : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a*v.1+b*v.2,c*v.1+d*v.2)

theorem orientation_transport (a b c d : ℤ) (v w : ℤ × ℤ) :
    det2 (lin a b c d v) (lin a b c d w) =
      (a*d-b*c)*det2 v w := by
  simp only [det2,lin]
  ring

def phase (v : ℤ × ℤ) : ℤ := det2 v (step v)

theorem phase_explicit (v : ℤ × ℤ) :
    phase v = v.1^2-2*v.2^2 := by
  simp only [phase,det2,step,G_A]
  ring

theorem phase_transport (v : ℤ × ℤ) :
    phase (step v) = -phase v := by
  have h := orientation_transport 1 2 1 1 v (step v)
  have he (w : ℤ × ℤ) : lin 1 2 1 1 w = step w := by
    apply Prod.ext <;> simp [lin,step,G_A]
  rw [he, he] at h
  change det2 (step v) (step (step v)) = -det2 v (step v)
  simpa using h

theorem antiform_unique (a b c : ℚ)
    (h : ∀ x y : ℚ,
      a*(x+2*y)^2+b*(x+2*y)*(x+y)+c*(x+y)^2 =
        -(a*x^2+b*x*y+c*y^2)) :
    b = 0 ∧ c = -2*a := by
  have h1 := h 1 0
  have h2 := h 1 1
  norm_num at h1 h2
  constructor <;> linarith

#print axioms parity_unique
#print axioms scalar_read_not_injective
#print axioms additive_read_not_injective
#print axioms unique_admissible
#print axioms additive_update_coordinates
#print axioms additive_update_unique
#print axioms injective_not_surjective_example
#print axioms word_to_step
#print axioms orientation_transport
#print axioms phase_transport
#print axioms antiform_unique

end TASA.GenesisRoot
