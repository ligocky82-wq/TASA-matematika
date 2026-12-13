import TASA.AppendixZ
import TASA.W15
import TASA.W16
import Mathlib

/-!
Marek Ligocký — Na počátku je slovo, v2.
New proof obligations G.1–G.7, isolated from the frozen v1.3.1 release.
The analytic comparison is downstream of the native integer operations.
-/
open scoped BigOperators
namespace TASA.Geneze
open TASA.AppendixY
noncomputable section

-- G.1: exact rational genealogy for arbitrary finite sets of distinct primes.
def address (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def cap (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p-1)
def primeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p
def density (S : Finset ℕ) : ℚ := (cap S : ℚ)/(address S : ℚ)

theorem prime_dvd_product (p : ℕ) (hp : Nat.Prime p) (S : Finset ℕ)
    (f : ℕ → ℕ) : p ∣ (∏ a ∈ S, f a) ↔ ∃ a ∈ S, p ∣ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨b,hb,hd⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,hd⟩
    · rintro ⟨b,(h | h),hd⟩
      · subst b
        exact Or.inl hd
      · exact Or.inr ⟨b,h,hd⟩

theorem address_pos (S : Finset ℕ) (hS : primeSet S) : 0 < address S := by
  unfold address
  exact Finset.prod_pos (fun p hp => (hS p hp).pos)

theorem cap_pos (S : Finset ℕ) (hS : primeSet S) : 0 < cap S := by
  unfold cap
  exact Finset.prod_pos (fun p hp => by have h := (hS p hp).one_lt; omega)

theorem largest_not_dvd_cap (S : Finset ℕ) (hS : primeSet S) (p : ℕ)
    (hp : Nat.Prime p) (hbound : ∀ a ∈ S, a ≤ p) : ¬ p ∣ cap S := by
  intro hd
  obtain ⟨a,ha,hda⟩ := (prime_dvd_product p hp S (fun a => a-1)).mp hd
  have ha1 := (hS a ha).one_lt
  have hle := Nat.le_of_dvd (show 0 < a-1 by omega) hda
  have hab := hbound a ha
  omega

theorem largest_present (S T : Finset ℕ) (hS : primeSet S) (hT : primeSet T)
    (p : ℕ) (hpS : p ∈ S) (hboundS : ∀ a ∈ S, a ≤ p)
    (hboundT : ∀ a ∈ T, a ≤ p)
    (he : cap S * address T = cap T * address S) : p ∈ T := by
  have hp := hS p hpS
  have hdS : p ∣ address S :=
    (prime_dvd_product p hp S id).mpr ⟨p,hpS,dvd_refl p⟩
  have hd : p ∣ cap T * address S := dvd_mul_of_dvd_right hdS _
  rw [← he] at hd
  have hdT := (hp.dvd_mul.mp hd).resolve_left (largest_not_dvd_cap S hS p hp hboundS)
  obtain ⟨a,ha,hda⟩ := (prime_dvd_product p hp T id).mp hdT
  have hle := Nat.le_of_dvd (hT a ha).pos hda
  have hge := hboundT a ha
  have heq : a = p := by omega
  simpa only [heq] using ha

theorem cap_erase (S : Finset ℕ) (p : ℕ) (h : p ∈ S) :
    cap S = (p-1)*cap (S.erase p) := by
  calc
    cap S = cap (insert p (S.erase p)) := congrArg cap (Finset.insert_erase h).symm
    _ = _ := by simp [cap, Finset.not_mem_erase]

theorem address_erase (S : Finset ℕ) (p : ℕ) (h : p ∈ S) :
    address S = p*address (S.erase p) := by
  calc
    address S = address (insert p (S.erase p)) := congrArg address (Finset.insert_erase h).symm
    _ = _ := by simp [address, Finset.not_mem_erase]

theorem cross_injective_bounded (n : ℕ) (S T : Finset ℕ)
    (hS : primeSet S) (hT : primeSet T)
    (hs : ∀ a ∈ S, a < n) (ht : ∀ a ∈ T, a < n)
    (he : cap S * address T = cap T * address S) : S = T := by
  classical
  induction n generalizing S T with
  | zero =>
    ext a
    constructor
    · intro ha
      exact False.elim (Nat.not_lt_zero a (hs a ha))
    · intro ha
      exact False.elim (Nat.not_lt_zero a (ht a ha))
  | succ n ih =>
    have hs' : ∀ a ∈ S, a ≤ n := fun a ha => Nat.le_of_lt_succ (hs a ha)
    have ht' : ∀ a ∈ T, a ≤ n := fun a ha => Nat.le_of_lt_succ (ht a ha)
    have hmem : n ∈ S ↔ n ∈ T :=
      ⟨fun h => largest_present S T hS hT n h hs' ht' he,
       fun h => largest_present T S hT hS n h ht' hs' he.symm⟩
    by_cases hn : n ∈ S
    · have hnt := hmem.mp hn
      have hp := hS n hn
      have hf : 0 < (n-1)*n := Nat.mul_pos (by have h := hp.one_lt; omega) hp.pos
      have hc : ((n-1)*n)*(cap (S.erase n)*address (T.erase n)) =
          ((n-1)*n)*(cap (T.erase n)*address (S.erase n)) := by
        calc
          _ = cap S * address T := by rw [cap_erase S n hn, address_erase T n hnt]; ring
          _ = cap T * address S := he
          _ = _ := by rw [cap_erase T n hnt, address_erase S n hn]; ring
      have hEq : S.erase n = T.erase n := by
        apply ih
        · intro a ha
          exact hS a (Finset.mem_erase.mp ha).2
        · intro a ha
          exact hT a (Finset.mem_erase.mp ha).2
        · intro a ha
          have hh := Finset.mem_erase.mp ha
          have hle := hs' a hh.2
          omega
        · intro a ha
          have hh := Finset.mem_erase.mp ha
          have hle := ht' a hh.2
          omega
        · exact Nat.eq_of_mul_eq_mul_left hf hc
      calc
        S = insert n (S.erase n) := (Finset.insert_erase hn).symm
        _ = insert n (T.erase n) := congrArg (insert n) hEq
        _ = T := Finset.insert_erase hnt
    · have hnt : n ∉ T := fun h => hn (hmem.mpr h)
      apply ih S T hS hT
      · intro a ha
        have hle := hs' a ha
        have hne : a ≠ n := fun h => hn (h ▸ ha)
        omega
      · intro a ha
        have hle := ht' a ha
        have hne : a ≠ n := fun h => hnt (h ▸ ha)
        omega
      · exact he

theorem density_injective (S T : Finset ℕ) (hS : primeSet S) (hT : primeSet T) :
    density S = density T ↔ S = T := by
  constructor
  · intro h
    have hs : (address S : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (address_pos S hS))
    have ht : (address T : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (address_pos T hT))
    have he := (div_eq_div_iff hs ht).mp h
    have hn : cap S * address T = cap T * address S := by exact_mod_cast he
    apply cross_injective_bounded ((S ∪ T).sup id + 1) S T hS hT
    · intro a ha
      have hh : a ∈ S ∪ T := Finset.mem_union.mpr (Or.inl ha)
      have hle : a ≤ (S ∪ T).sup id := Finset.le_sup (f := id) hh
      omega
    · intro a ha
      have hh : a ∈ S ∪ T := Finset.mem_union.mpr (Or.inr ha)
      have hle : a ≤ (S ∪ T).sup id := Finset.le_sup (f := id) hh
      omega
    · exact hn
  · rintro rfl
    rfl

theorem generator_from_branches (C r : ℚ) (hC : C ≠ 0) :
    1+((r-1)*C)/C=r := by
  field_simp [hC]

def chainSet : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => insert (Final.generator j) (chainSet j)

theorem chainSet_prime (j : ℕ) : primeSet (chainSet j) := by
  induction j with
  | zero => simp [primeSet,chainSet]
  | succ j ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with he | hm
    · rw [he]; exact Final.generator_prime j
    · exact ih p hm

theorem chainSet_address (j : ℕ) : address (chainSet j) = Final.modulus j := by
  induction j with
  | zero => simp [chainSet,address,Final.modulus_zero]
  | succ j ih =>
    have hnot : Final.generator j ∉ chainSet j := by
      intro h
      apply Final.generator_missing j
      rw [← ih]
      exact (prime_dvd_product _ (Final.generator_prime j) _ id).mpr
        ⟨_,h,dvd_refl _⟩
    change address (insert (Final.generator j) (chainSet j)) = _
    rw [Final.modulus_step]
    unfold address at ih ⊢
    rw [Finset.prod_insert hnot, ih, mul_comm]

theorem chainSet_cap (j : ℕ) : (cap (chainSet j) : ℤ) =
    Reference.capacity (Final.modulus j) := by
  induction j with
  | zero => simp [chainSet,cap,Final.modulus_zero,Reference.capacity,Final.unit_count]
  | succ j ih =>
    have hnot : Final.generator j ∉ chainSet j := by
      intro h
      apply Final.generator_missing j
      rw [← chainSet_address j]
      exact (prime_dvd_product _ (Final.generator_prime j) _ id).mpr ⟨_,h,dvd_refl _⟩
    change (cap (insert (Final.generator j) (chainSet j)) : ℤ) = _
    have hc : cap (insert (Final.generator j) (chainSet j)) =
        (Final.generator j-1)*cap (chainSet j) := by simp [cap,Finset.prod_insert hnot]
    rw [hc,Nat.cast_mul,Nat.cast_sub (Nat.one_le_of_lt (Final.generator_prime j).one_lt),
      Nat.cast_one,ih,TASA.AppendixZ.capacity_step]

-- G.2: normalization of the real native arithmetic functions.
def nativeAF (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨Operations.nativeWord m, by simp [Operations.nativeWord]⟩

def impulse (r : ℕ) (hr : 0 < r) : ArithmeticFunction ℤ :=
  ⟨fun n => if n=r then 1 else 0, by simp [Nat.ne_of_lt hr]⟩

-- Restriction to the native coprime support preserves Dirichlet multiplication.
-- Mathlib v4.19 has the Möbius inverse of zeta but not the newer general unit criterion.
def restrictAF (m : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if Nat.Coprime n m then f n else 0, by simp⟩

theorem restrictAF_mul (m : ℕ) (f g : ArithmeticFunction ℤ) :
    restrictAF m (f*g) = restrictAF m f * restrictAF m g := by
  ext n
  change (if Nat.Coprime n m then (f*g) n else 0) =
    (restrictAF m f * restrictAF m g) n
  simp only [ArithmeticFunction.mul_apply]
  by_cases hc : Nat.Coprime n m
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro a ha
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hh : Nat.Coprime m (a.1*a.2) := by rw [hprod]; exact hc.symm
    have hab := (Zoom.coprime_product m a.1 a.2).mp hh
    change f a.1*g a.2 =
      (if Nat.Coprime a.1 m then f a.1 else 0) *
        (if Nat.Coprime a.2 m then g a.2 else 0)
    rw [if_pos hab.1.symm,if_pos hab.2.symm]
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    change (if Nat.Coprime a.1 m then f a.1 else 0) *
      (if Nat.Coprime a.2 m then g a.2 else 0) = 0
    by_cases h1 : Nat.Coprime a.1 m
    · have h2 : ¬ Nat.Coprime a.2 m := by
        intro h2
        apply hc
        rw [← hprod]
        exact ((Zoom.coprime_product m a.1 a.2).mpr ⟨h1.symm,h2.symm⟩).symm
      simp [h2]
    · simp [h1]

theorem restrictAF_one (m : ℕ) : restrictAF m 1 = 1 := by
  ext n
  change (if Nat.Coprime n m then (1:ArithmeticFunction ℤ) n else 0) =
    (1:ArithmeticFunction ℤ) n
  by_cases h : n=1
  · subst n
    simp
  · simp [ArithmeticFunction.one_apply,h]

theorem nativeAF_restrict (m : ℕ) :
    nativeAF m = restrictAF m (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  ext n
  change Operations.nativeWord m n =
    if Nat.Coprime n m then (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) n else 0
  by_cases hn : n=0
  · subst n
    simp [Operations.nativeWord]
  · by_cases hc : Nat.Coprime n m
    · rw [if_pos hc,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn]
      simp [Operations.nativeWord,hn,Reference.bit_of_coprime n m (Nat.pos_of_ne_zero hn) hc]
    · rw [if_neg hc]
      simp [Operations.nativeWord,hn,Reference.bit_of_not_coprime n m (Nat.pos_of_ne_zero hn) hc]

theorem nativeAF_moebius_inverse (m : ℕ) :
    nativeAF m * restrictAF m ArithmeticFunction.moebius = 1 := by
  rw [nativeAF_restrict,← restrictAF_mul,ArithmeticFunction.coe_zeta_mul_moebius,
    restrictAF_one]

theorem nativeAF_isUnit (m : ℕ) : IsUnit (nativeAF m) := by
  refine ⟨⟨nativeAF m,restrictAF m ArithmeticFunction.moebius,
    nativeAF_moebius_inverse m,?_⟩,rfl⟩
  rw [mul_comm]
  exact nativeAF_moebius_inverse m

theorem nativeAF_inverse_exists (m : ℕ) :
    ∃ u : ArithmeticFunction ℤ, nativeAF m*u=1 := by
  obtain ⟨u,hu⟩ := nativeAF_isUnit m
  refine ⟨↑(u⁻¹),?_⟩
  rw [← hu]
  simp

theorem impulse_mul_read (r n : ℕ) (hr : 0 < r) (hn : n ≠ 0)
    (f : ArithmeticFunction ℤ) :
    (impulse r hr*f) n = if r ∣ n then f (n/r) else 0 := by
  rw [ArithmeticFunction.mul_apply]
  change (∑ a ∈ n.divisorsAntidiagonal, (if a.1=r then (1:ℤ) else 0)*f a.2) = _
  by_cases hd : r ∣ n
  · rw [if_pos hd]
    have hprod : r*(n/r)=n := by rw [Nat.mul_comm,Nat.div_mul_cancel hd]
    have hmem : (r,n/r) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,hn⟩
    rw [Finset.sum_eq_single (r,n/r)]
    · simp
    · intro a ha hne
      rcases a with ⟨u,v⟩
      by_cases hu : u=r
      · subst u
        have hv : v=n/r :=
          Nat.eq_of_mul_eq_mul_left hr ((Nat.mem_divisorsAntidiagonal.mp ha).1.trans hprod.symm)
        exact (hne (by rw [hv])).elim
      · simp [hu]
    · exact fun h => (h hmem).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a.1 ≠ r := by
      intro he
      apply hd
      exact ⟨a.2,by simpa only [he] using (Nat.mem_divisorsAntidiagonal.mp ha).1.symm⟩
    simp [hne]

theorem nativeAF_split (m r : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    nativeAF (m*r) = nativeAF m-impulse r hp.pos*nativeAF m := by
  ext n
  by_cases hn : n=0
  · subst n
    simp
  · change Operations.nativeWord (m*r) n = Operations.nativeWord m n -
      (impulse r hp.pos*nativeAF m) n
    rw [impulse_mul_read r n hp.pos hn]
    have hb := Zoom.bit_split n m r (Nat.pos_of_ne_zero hn) hp hc
    by_cases hd : r ∣ n
    · have hq : n/r ≠ 0 := by
        intro hz
        have hh := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at hh
        exact hn hh.symm
      simpa [Operations.nativeWord,nativeAF,hn,hd,hq] using hb
    · simpa [Operations.nativeWord,nativeAF,hn,hd] using hb

theorem normalized_native_branches (m r : ℕ) (hp : Nat.Prime r)
    (hc : Nat.Coprime r m) :
    ∃ u : ArithmeticFunction ℤ,
      nativeAF m*u=1 ∧
      nativeAF (m*r)*u=1-impulse r hp.pos ∧
      (impulse r hp.pos*nativeAF m)*u=impulse r hp.pos ∧
      (nativeAF (m*r)+impulse r hp.pos*nativeAF m)*u=1 ∧
      (nativeAF (m*r)-impulse r hp.pos*nativeAF m)*u=1-2*impulse r hp.pos := by
  obtain ⟨u,hu⟩ := nativeAF_inverse_exists m
  have hb : (impulse r hp.pos*nativeAF m)*u=impulse r hp.pos := by rw [mul_assoc,hu,mul_one]
  have ha : nativeAF (m*r)*u=1-impulse r hp.pos := by
    rw [nativeAF_split m r hp hc,sub_mul,hu,hb]
  refine ⟨u,hu,ha,hb,?_,?_⟩
  · rw [add_mul,ha,hb]; ring
  · rw [sub_mul,ha,hb]; ring

theorem difference_inverse (j : ℕ) :
    TASA.W15_twoTermConv 2 (TASA.W15_inverseCoeff 2) j = if j=0 then 1 else 0 :=
  TASA.W15_native_inverse 2 j

theorem difference_residual (J : ℕ) :
    (1-Polynomial.C (2:ℤ)*Polynomial.X)*TASA.W15_geom 2 J =
      1-(Polynomial.C (2:ℤ)*Polynomial.X)^(J+1) :=
  TASA.W15_geometric_residual 2 J

theorem difference_tail_leaves (r N k : ℕ) (hr : 1 < r) (hk : N ≤ k) :
    N < r^(k+1) := by
  have h : ∀ j : ℕ, j+1 ≤ r^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hmul := Nat.mul_le_mul ih (show 2 ≤ r by omega)
      omega
  have hh := h (k+1)
  omega

-- G.3: both actual analytic branch multipliers and arbitrary finite choices.
def branchFactor (r : ℝ) (removed : Bool) (s : ℂ) : ℂ :=
  if removed then (r : ℂ)^(-s) else Spectrum.eulerFactor r s

theorem branchFactor_nonzero (r : ℝ) (hr : 1 < r) (b : Bool) (s : ℂ)
    (hs : 0 < s.re) : branchFactor r b s ≠ 0 := by
  cases b
  · simpa [branchFactor] using Spectrum.eulerFactor_nonzero r hr s hs
  · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
    simp [branchFactor, Complex.cpow_ne_zero_iff, hr0]

theorem branch_zero_set (f : ℂ → ℂ) (r : ℝ) (hr : 1 < r) (b : Bool) :
    Spectrum.stripZeros (fun s => branchFactor r b s*f s) = Spectrum.stripZeros f := by
  ext s
  change (0 < s.re ∧ s.re < 1 ∧ branchFactor r b s*f s=0) ↔
    (0 < s.re ∧ s.re < 1 ∧ f s=0)
  constructor
  · rintro ⟨hs,ht,hz⟩
    exact ⟨hs,ht,(mul_eq_zero.mp hz).resolve_left (branchFactor_nonzero r hr b s hs)⟩
  · rintro ⟨hs,ht,hz⟩
    exact ⟨hs,ht,by rw [hz,mul_zero]⟩

def branchImage (f : ℂ → ℂ) : List (ℝ × Bool) → ℂ → ℂ
  | [], s => f s
  | (r,b)::xs, s => branchFactor r b s*branchImage f xs s

theorem all_branch_zeros (f : ℂ → ℂ) (xs : List (ℝ × Bool))
    (h : ∀ x ∈ xs, 1 < x.1) :
    Spectrum.stripZeros (branchImage f xs) = Spectrum.stripZeros f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    change Spectrum.stripZeros (fun s => branchFactor r b s*branchImage f xs s) = _
    have hr : 1 < r := h (r,b) (List.mem_cons_self ..)
    rw [branch_zero_set _ r hr b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem branch_sum (r : ℝ) (f : ℂ → ℂ) (s : ℂ) :
    branchFactor r false s*f s+branchFactor r true s*f s=f s := by
  simp [branchFactor,Spectrum.eulerFactor]
  ring

theorem branch_difference (r : ℝ) (f : ℂ → ℂ) (s : ℂ) :
    branchFactor r false s*f s-branchFactor r true s*f s=
      (1-2*(r : ℂ)^(-s))*f s := by
  simp [branchFactor,Spectrum.eulerFactor]
  ring

theorem branch_choices_card (k : ℕ) : Fintype.card (Fin k → Bool)=2^k := by simp

theorem actual_removed_image (m r : ℕ) (hr : 0 < r) (s : ℂ) (hs : 1 < s.re) :
    LSeries (LSeries.convolution (Operations.deltaAt r) (Operations.dirCoeff m)) s =
      (r : ℂ)^(-s)*LSeries (Operations.dirCoeff m) s := by
  rw [LSeries_convolution' (Operations.delta_summable r s hs)
    (Operations.dir_summable m s hs), Operations.delta_read r hr s]

theorem actual_retained_image (m r : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (Operations.dirCoeff (m*r)) s =
      branchFactor (r : ℝ) false s*LSeries (Operations.dirCoeff m) s := by
  simpa [branchFactor] using Operations.dirichlet_zoom m r hp hc s hs

-- G.4: opposite integer phase residues in a common refined period.
def removedResidue (m r X : ℕ) : ℤ :=
  ((m*r : ℕ):ℤ)*Y_count m (X/r)-Reference.capacity m*(X:ℤ)

theorem removed_residue_law (m r X : ℕ) :
    removedResidue m r X =
      (r:ℤ)*Reference.residue m (X/r)-Reference.capacity m*((X%r:ℕ):ℤ) := by
  have hx : (X:ℤ)=(r:ℤ)*((X/r:ℕ):ℤ)+((X%r:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod X r).symm
  unfold removedResidue Reference.residue Y_res
  simp only [Nat.cast_mul]
  linear_combination -Reference.capacity m * hx

theorem paired_residue (m r X : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    Reference.residue (m*r) X =
      (r:ℤ)*(Reference.residue m X-Reference.residue m (X/r))+
        Reference.capacity m*((X%r:ℕ):ℤ) ∧
    removedResidue m r X =
      (r:ℤ)*Reference.residue m (X/r)-Reference.capacity m*((X%r:ℕ):ℤ) ∧
    Reference.residue (m*r) X+removedResidue m r X=(r:ℤ)*Reference.residue m X := by
  refine ⟨Reference.residue_zoom m r X hp hc,removed_residue_law m r X,?_⟩
  rw [Reference.residue_zoom m r X hp hc,removed_residue_law]
  ring

-- G.5: actual generated layers, eventual unit coefficients and spectral tail.
def chainList : ℕ → List ℕ
  | 0 => []
  | j+1 => Final.generator j :: chainList j

theorem chainList_prod (j : ℕ) : (chainList j).prod=Final.modulus j := by
  induction j with
  | zero => simp [chainList,Final.modulus_zero]
  | succ j ih => simp [chainList,ih,Final.modulus_step,mul_comm]

theorem chainList_valid (j : ℕ) : Operations.validLayers (chainList j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    change Nat.Prime (Final.generator j) ∧
      Nat.Coprime (Final.generator j) (chainList j).prod ∧
      Operations.validLayers (chainList j)
    rw [chainList_prod]
    exact ⟨Final.generator_prime j,Final.generator_coprime j,ih⟩

def chainImage (j : ℕ) : ℂ → ℂ := Operations.productImage (chainList j)

theorem chain_image_agrees (j : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeries (Operations.dirCoeff (Final.modulus j)) s=chainImage j s := by
  rw [← chainList_prod j]
  exact Operations.product_image_eq _ (chainList_valid j) s hs

theorem chain_zeros (j : ℕ) :
    Spectrum.stripZeros (chainImage j)=Spectrum.stripZeros riemannZeta :=
  Operations.product_image_zero_set _ (chainList_valid j)

theorem coefficients_eventually_unit (n : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, Operations.nativeWord (Final.modulus j) n =
      if n=1 then 1 else 0 := by
  refine ⟨n,?_⟩
  intro j hj
  by_cases hn0 : n=0
  · subst n; simp [Operations.nativeWord]
  by_cases hn1 : n=1
  · subst n; simp [Operations.nativeWord,Reference.bit_one]
  have hnp : 1 < n := by omega
  have hp := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd n
  have hle := Nat.le_of_dvd (show 0 < n by omega) hd
  have hg := Final.generator_lower j
  have hlt : n.minFac < Final.generator j := by omega
  have hnc : ¬ Nat.Coprime n (Final.modulus j) :=
    Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac,hp,hd,TASA.AppendixZ.earlier_prime_present j n.minFac hp hlt⟩
  simp [Operations.nativeWord,hn0,hn1,
    Reference.bit_of_not_coprime n _ (by omega) hnc]

theorem persistent_spectral_tail (j : ℕ) (s : ℂ)
    (hs : s ∈ Spectrum.stripZeros riemannZeta) : chainImage j s-1 = -1 := by
  have hh : s ∈ Spectrum.stripZeros (chainImage j) := by rw [chain_zeros]; exact hs
  change 0 < s.re ∧ s.re < 1 ∧ chainImage j s=0 at hh
  rw [hh.2.2,zero_sub]

theorem spectral_limit_obstruction (s : ℂ) (hs : s ∈ Spectrum.stripZeros riemannZeta) :
    (∀ j, chainImage j s=0) ∧ (1:ℂ) ≠ 0 := by
  refine ⟨?_,one_ne_zero⟩
  intro j
  have hh : s ∈ Spectrum.stripZeros (chainImage j) := by rw [chain_zeros]; exact hs
  exact hh.2.2

-- G.6: exact pair readout of the actual native mask at arbitrary horizon.
def pairRead (m n : ℕ) : Prop :=
  ∃ a b : ℕ, 1<a ∧ 1<b ∧ a*b=n ∧ Nat.Coprime a m ∧ Nat.Coprime b m

theorem pair_read_prime (m n : ℕ) (hn : 1<n) (hc : Nat.Coprime n m) :
    ¬ pairRead m n ↔ Nat.Prime n := by
  constructor
  · intro h
    by_contra hp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨b,hb⟩ := Nat.minFac_dvd n
    have ha := hmin.one_lt
    have hb1 : 1<b := by
      by_contra h
      have hh : b=0 ∨ b=1 := by omega
      rcases hh with hh | hh
      · rw [hh,mul_zero] at hb; omega
      · rw [hh,mul_one] at hb
        exact hp (hb.symm ▸ hmin)
    have hprod : Nat.Coprime m (n.minFac*b) := by rw [← hb]; exact hc.symm
    have hh := (Zoom.coprime_product m n.minFac b).mp hprod
    exact h ⟨n.minFac,b,ha,hb1,hb.symm,hh.1.symm,hh.2.symm⟩
  · intro hp h
    obtain ⟨a,b,ha,hb,he,_,_⟩ := h
    have hd : a ∣ n := ⟨b,he.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · omega
    · subst n
      have hlt := Nat.mul_lt_mul_of_pos_left hb (show 0<a by omega)
      simp only [mul_one] at hlt
      omega

theorem native_pair_read (m n : ℕ) : pairRead m n ↔
    ∃ a b : ℕ, 1<a ∧ 1<b ∧ a*b=n ∧ Y_bit a m=1 ∧ Y_bit b m=1 := by
  constructor
  · rintro ⟨a,b,ha,hb,he,hac,hbc⟩
    exact ⟨a,b,ha,hb,he,Reference.bit_of_coprime a m (by omega) hac,
      Reference.bit_of_coprime b m (by omega) hbc⟩
  · rintro ⟨a,b,ha,hb,he,hab,hbb⟩
    refine ⟨a,b,ha,hb,he,?_,?_⟩
    · by_contra h
      rw [Reference.bit_of_not_coprime a m (by omega) h] at hab
      omega
    · by_contra h
      rw [Reference.bit_of_not_coprime b m (by omega) h] at hbb
      omega

def correctedPair (j n : ℕ) : ℤ := by
  classical
  exact if n < Final.generator j then TASA.AppendixZ.prediction j n
  else if Nat.Coprime n (Final.modulus j) ∧ ¬ pairRead (Final.modulus j) n then 1 else 0

theorem corrected_pair_exact (j n : ℕ) :
    correctedPair j n = if Nat.Prime n then 1 else 0 := by
  classical
  unfold correctedPair
  split
  · unfold TASA.AppendixZ.prediction
    rename_i h
    rw [if_pos h,Y_primeBit_correct]
  · rename_i h
    have hq := (Final.generator_prime j).one_lt
    have hn : 1<n := by omega
    by_cases hp : Nat.Prime n
    · have hc := TASA.AppendixZ.later_prime_coprime j n hp (by omega)
      simp [hp,hc,(pair_read_prime _ _ hn hc).mpr hp]
    · rw [if_neg hp,if_neg]
      intro hh
      exact hp ((pair_read_prime _ _ hn hh.1).mp hh.2)

theorem rough_lower (j n : ℕ) (hn : 1<n)
    (hc : Nat.Coprime n (Final.modulus j)) : Final.generator j ≤ n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have hle := Nat.le_of_dvd (show 0<n by omega) hd
  by_contra h
  have hl : n.minFac < Final.generator j := by omega
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨n.minFac,hp,hd,TASA.AppendixZ.earlier_prime_present j n.minFac hp hl⟩) hc

theorem rough_composite_lower (j n : ℕ) (hn : 1<n)
    (hc : Nat.Coprime n (Final.modulus j)) (hp : ¬ Nat.Prime n) :
    Final.generator j * Final.generator j ≤ n := by
  have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle : Final.generator j ≤ n.minFac := by
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨n.minFac,hmin,Nat.minFac_dvd n,
      TASA.AppendixZ.earlier_prime_present j n.minFac hmin (by omega)⟩) hc
  have hs := Nat.minFac_sq_le_self (by omega : 0<n) hp
  simp only [pow_two] at hs
  exact (Nat.mul_le_mul hle hle).trans hs

theorem cubic_pair_factors_prime (j a b : ℕ) (ha : 1<a) (hb : 1<b)
    (hac : Nat.Coprime a (Final.modulus j)) (hbc : Nat.Coprime b (Final.modulus j))
    (hh : a*b < Final.generator j ^ 3) : Nat.Prime a ∧ Nat.Prime b := by
  constructor
  · by_contra h
    have hle := Nat.mul_le_mul (rough_composite_lower j a ha hac h) (rough_lower j b hb hbc)
    rw [show Final.generator j*Final.generator j*Final.generator j =
      Final.generator j^3 by ring] at hle
    omega
  · by_contra h
    have hle := Nat.mul_le_mul (rough_lower j a ha hac) (rough_composite_lower j b hb hbc h)
    rw [show Final.generator j*(Final.generator j*Final.generator j) =
      Final.generator j^3 by ring] at hle
    omega

theorem depth_lower (q : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, q ≤ a) :
    q^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    calc
      _ = q*q^xs.length := by ring
      _ ≤ a*xs.prod := Nat.mul_le_mul ha hs

-- G.7: a joint certificate, not an identification of geometric and zeta zeros.
theorem pell_signature (v : ℚ × ℚ) (hv : TASA.W16_Q v=1) :
    TASA.W16_Q v=1 ∧
    TASA.W16_L v (TASA.W16_sub (TASA.W16_P v) v)+
      TASA.W16_Q (TASA.W16_sub (TASA.W16_P v) v)=0 ∧
    TASA.W16_Q (TASA.W16_P v)=1 := by
  have h := TASA.W16_P_certificate v
  refine ⟨hv,?_,?_⟩
  · rw [h.1,h.2.1]; ring
  · linarith only [hv,h.2.2]

theorem phase_signature (m r X : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    Reference.capacity m*((X%r:ℕ):ℤ) + (-(Reference.capacity m*((X%r:ℕ):ℤ)))=0 ∧
    Reference.residue (m*r) X+removedResidue m r X=(r:ℤ)*Reference.residue m X := by
  exact ⟨by ring,(paired_residue m r X hp hc).2.2⟩

#print axioms density_injective
#print axioms chainSet_cap
#print axioms normalized_native_branches
#print axioms difference_inverse
#print axioms difference_residual
#print axioms difference_tail_leaves
#print axioms all_branch_zeros
#print axioms actual_removed_image
#print axioms paired_residue
#print axioms coefficients_eventually_unit
#print axioms persistent_spectral_tail
#print axioms spectral_limit_obstruction
#print axioms corrected_pair_exact
#print axioms cubic_pair_factors_prime
#print axioms depth_lower
#print axioms pell_signature
#print axioms phase_signature

end
end TASA.Geneze
