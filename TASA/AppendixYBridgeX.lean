import TASA.AppendixYConfrontation

open scoped BigOperators

namespace TASA.AppendixY.BridgeX

-- Explicit link from the unit-word root to the closing module (X.2, X.4).
def rootN (n : ℕ) : ℕ :=
  Int.gcd ((orbit (2*n)).1-1) (orbit (2*n)).2

theorem rootN_eq (n : ℕ) : rootN n = MPH_N n := by
  simp only [rootN, G_full_tick, MPH_N, MPH_x, MPH_y]

theorem X_orientation (n : ℕ) :
    Q (orbit n) = (-1 : ℤ)^n ∧ Q (T (orbit n)) = -Q (orbit n) :=
  ⟨orbit_invariant n, pell_invariant (orbit n)⟩

theorem X_full_order (n : ℕ) (hn : 0 < n) :
    orderOf (MPH_modP (rootN n)) = n := by
  rw [rootN_eq]
  exact MPH_exact_order n hn

-- X.3: both directions of divisibility and equality.
theorem X3_dvd (a b : ℕ) (ha : 0 < a) :
    rootN a ∣ rootN b ↔ a ∣ b := by
  simp only [rootN_eq]
  constructor
  · intro h
    have hr := (MPH_mod_return_iff (MPH_N a) b).mpr h
    have ho := orderOf_dvd_of_pow_eq_one hr
    rwa [MPH_exact_order a ha] at ho
  · exact GC_N_dvd a b

theorem X3_gcd (a b : ℕ) :
    Nat.gcd (rootN a) (rootN b) = rootN (Nat.gcd a b) := by
  simp only [rootN_eq, GC_N_gcd]

theorem X3_equal (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    rootN a = rootN b ↔ a = b := by
  simp only [rootN_eq]
  exact ⟨Y_order_injective a b ha hb, fun h => congrArg MPH_N h⟩

theorem X3_coprime (a b : ℕ) (ha : 0 < a) :
    Nat.gcd (rootN a) (rootN b) = 2 ↔ Nat.gcd a b = 1 := by
  simpa only [rootN_eq] using Y_coprime a b ha

-- X.4: compatibility of the exponent update.
theorem X4_shift (n k : ℕ) :
    MPH_modP (rootN n) ^ (k+1) =
      MPH_modP (rootN n) * MPH_modP (rootN n)^k := by
  rw [pow_succ']

-- X.7: determinant of the scale change (equation 23).
theorem X7_scale_det (m c p : ℤ) :
    m*((p-1)*c)-c*(p*m) = -m*c := by ring

-- X.9: the next generator is specified without a primality oracle.
def admissible (m a : ℕ) : Prop :=
  1 < a ∧ Nat.gcd (rootN a) (rootN m) = 2

instance (m a : ℕ) : Decidable (admissible m a) := by
  unfold admissible
  infer_instance

theorem X9_exists (m : ℕ) (hm : 0 < m) : ∃ a, admissible m a := by
  refine ⟨1+m, by omega, ?_⟩
  apply (X3_coprime (1+m) m (by omega)).2
  simp [Nat.gcd_add_self_left]

noncomputable def nextGenerator (m : ℕ) (hm : 0 < m) : ℕ :=
  Nat.find (X9_exists m hm)

theorem X9_next_spec (m : ℕ) (hm : 0 < m) :
    admissible m (nextGenerator m hm) :=
  Nat.find_spec (X9_exists m hm)

theorem X9_next_min (m : ℕ) (hm : 0 < m) (a : ℕ)
    (ha : admissible m a) : nextGenerator m hm ≤ a :=
  Nat.find_min' (X9_exists m hm) ha

theorem X9_next_prime (m : ℕ) (hm : 0 < m) :
    Nat.Prime (nextGenerator m hm) := by
  let a := nextGenerator m hm
  have ha : admissible m a := X9_next_spec m hm
  have hpos : 1 < a := ha.1
  have hc := (X3_coprime a m (by omega)).1 ha.2
  by_contra hn
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ a)).mp hn
  have hp := Nat.minFac_prime (by omega : a ≠ 1)
  have hd : Nat.gcd a.minFac m ∣ Nat.gcd a m :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.minFac_dvd a))
      (Nat.gcd_dvd_right _ _)
  rw [hc] at hd
  have hg := Nat.dvd_one.mp hd
  have hvalid : admissible m a.minFac :=
    ⟨hp.one_lt, (X3_coprime a.minFac m hp.pos).2 hg⟩
  have hmin := X9_next_min m hm a.minFac hvalid
  change a ≤ a.minFac at hmin
  omega

theorem X9_next_least_missing_prime (m : ℕ) (hm : 0 < m) :
    Nat.Prime (nextGenerator m hm) ∧
    ¬ nextGenerator m hm ∣ m ∧
    ∀ q : ℕ, Nat.Prime q → ¬ q ∣ m → nextGenerator m hm ≤ q := by
  have ha := X9_next_spec m hm
  have hp := X9_next_prime m hm
  refine ⟨hp, ?_, ?_⟩
  · intro hd
    have hg := (X3_coprime _ _ hp.pos).1 ha.2
    have hv : nextGenerator m hm ∣ Nat.gcd (nextGenerator m hm) m :=
      Nat.dvd_gcd (dvd_refl _) hd
    rw [hg] at hv
    have he := Nat.dvd_one.mp hv
    have hh := hp.one_lt
    omega
  · intro q hq hnd
    have hd := Nat.gcd_dvd_left q m
    rcases (Nat.dvd_prime hq).mp hd with he | he
    · exact X9_next_min m hm q ⟨hq.one_lt, (X3_coprime q m hq.pos).2 he⟩
    · exfalso
      apply hnd
      rw [← he]
      exact Nat.gcd_dvd_right q m

-- X.10 and X.11: exact bounds, periodicity and residue transport.
theorem X10_period (m x : ℕ) :
    Y_count m (m+x) = Y_count m m + Y_count m x :=
  Y_count_period m x

theorem X10_bound (m x : ℕ) (hm : 0 < m) :
    |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) :=
  Y_global_bound m x hm

theorem X11_transport (m c p x q t s u : ℤ) (hx : x = p*q+t) :
    Y_res (m*p) ((p-1)*c) x (s-u) =
      p*Y_res m c x s-p*Y_res m c q u+c*t :=
  Y_res_step m c p x q t s u hx

-- X.12: the universal output is defined using the root, not a prime test.
def rootBit (a m : ℕ) : ℤ :=
  if Nat.gcd (rootN a) (rootN m) = 2 then 1 else 0

def rootPrimeBit (a : ℕ) : ℤ :=
  if 1 < a then rootBit a (a-1).factorial else 0

def rootHorizonBit (h a : ℕ) : ℤ :=
  if a ≤ h then rootPrimeBit a else if 1 < a then rootBit a h.factorial else 0

theorem rootBit_eq (a m : ℕ) : rootBit a m = Y_bit a m := by
  simp [rootBit, Y_bit, rootN_eq]

theorem rootHorizon_eq (h a : ℕ) : rootHorizonBit h a = Y_horizonBit h a := by
  simp [rootHorizonBit, rootPrimeBit, Y_horizonBit, Y_primeBit, rootBit_eq]

theorem X12_root_exact (X a : ℕ) (ha : a ≤ X) :
    rootHorizonBit (Nat.sqrt X) a = if Nat.Prime a then 1 else 0 := by
  rw [rootHorizon_eq]
  exact (Y_main_all X).1 a ha

theorem X12_root_count (X : ℕ) :
    (∑ a ∈ Finset.range X, rootHorizonBit (Nat.sqrt X) (a+1)) =
      Y_primeCount X := by
  simp only [rootHorizon_eq]
  exact (Y_main_all X).2.1

#print axioms X3_dvd
#print axioms X9_next_least_missing_prime
#print axioms X12_root_exact
#print axioms X12_root_count

end TASA.AppendixY.BridgeX
