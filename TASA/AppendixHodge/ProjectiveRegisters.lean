import TASA.AppendixHodge.CurrentBridge

/-!
Projective register presentation. The native integer basis and product
increment are reused from the frozen source. Field coefficients belong to
the comparison input, not to the arithmetic generator. The algebraic
geometric interpretation (quadratic presentation and graph transport) is
given in APPENDIX-HODGE.md.
-/
namespace UDG.HodgeAudit

section NativePair
variable {F : Type*} [Field F]

-- Consecutive columns of the original Phase orbit, over the supplied field.
def nativePairWrite (n : ℕ) (v : F × F) : F × F :=
  ((TASA.GenezeII.Phase.p n : F)*v.1 +
      (TASA.GenezeII.Phase.p (n+1) : F)*v.2,
    (TASA.GenezeII.Phase.q n : F)*v.1 +
      (TASA.GenezeII.Phase.q (n+1) : F)*v.2)

def nativePairRead (n : ℕ) (v : F × F) : F × F :=
  ((-1 : F)^n*((TASA.GenezeII.Phase.q (n+1) : F)*v.1 -
      (TASA.GenezeII.Phase.p (n+1) : F)*v.2),
    (-1 : F)^n*((TASA.GenezeII.Phase.p n : F)*v.2 -
      (TASA.GenezeII.Phase.q n : F)*v.1))

theorem native_det_in_field (n : ℕ) :
    (TASA.GenezeII.Phase.p n : F)*(TASA.GenezeII.Phase.q (n+1) : F) -
      (TASA.GenezeII.Phase.q n : F)*(TASA.GenezeII.Phase.p (n+1) : F) =
      (-1 : F)^n := by
  have h := congrArg (fun z : ℤ => (z : F))
    (TASA.GenezeII.Phase.determinant_adjacent n)
  push_cast at h
  exact h

theorem native_pair_roundtrip (n : ℕ) (v : F × F) :
    nativePairRead n (nativePairWrite n v) = v ∧
      nativePairWrite n (nativePairRead n v) = v := by
  have hunit : (-1 : F)^n *
      ((TASA.GenezeII.Phase.p n : F)*(TASA.GenezeII.Phase.q (n+1) : F) -
       (TASA.GenezeII.Phase.q n : F)*(TASA.GenezeII.Phase.p (n+1) : F)) = 1 := by
    rw [native_det_in_field, ← mul_pow]
    simp
  constructor
  · apply Prod.ext
    · simp only [nativePairRead, nativePairWrite]
      linear_combination v.1 * hunit
    · simp only [nativePairRead, nativePairWrite]
      linear_combination v.2 * hunit
  · apply Prod.ext
    · simp only [nativePairRead, nativePairWrite]
      linear_combination v.1 * hunit
    · simp only [nativePairRead, nativePairWrite]
      linear_combination v.2 * hunit

end NativePair

section Quadratic
variable {F : Type*} [Field F] {ι : Type*}

def quadraticRegister (x : ι → F) : ι → ι → F :=
  fun i j => x i * x j

def quadraticCompatible (Y : ι → ι → F) : Prop :=
  (∀ i j, Y i j = Y j i) ∧
  (∀ i j a, Y i j * Y a a = Y i a * Y a j)

def chartRead (Y : ι → ι → F) (a : ι) : ι → F :=
  fun i => Y i a / Y a a

-- The exact nonlinear increment is the original W16 identity.
theorem quadratic_register_tick {A : Type*} (s : A → A)
    (x : A → ι → F) (a : A) (i j : ι) :
    quadraticRegister (x (s a)) i j - quadraticRegister (x a) i j =
      x a i*(x (s a) j-x a j) + x a j*(x (s a) i-x a i) +
        (x (s a) i-x a i)*(x (s a) j-x a j) :=
  TASA.W16_shift_product s (fun t => x t i) (fun t => x t j) a

theorem quadratic_register_compatible (x : ι → F) :
    quadraticCompatible (quadraticRegister x) := by
  constructor
  · intro i j
    exact mul_comm _ _
  · intro i j a
    simp only [quadraticRegister]
    ring

-- A nonzero compatible projective register always has a diagonal chart.
theorem quadratic_diagonal_chart (Y : ι → ι → F)
    (h : quadraticCompatible Y) (hn : ∃ i j, Y i j ≠ 0) :
    ∃ a, Y a a ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hn
  refine ⟨i, ?_⟩
  intro hi
  have he := h.2 i i j
  rw [hi, zero_mul, h.1 j i] at he
  exact hij ((mul_eq_zero.mp he.symm).elim id id)

theorem quadratic_chart_reconstruct (Y : ι → ι → F)
    (h : quadraticCompatible Y) (a : ι) (ha : Y a a ≠ 0) (i j : ι) :
    Y i j = Y a a * quadraticRegister (chartRead Y a) i j := by
  have he := h.2 i j a
  rw [h.1 a j] at he
  change Y i j = Y a a * ((Y i a / Y a a) * (Y j a / Y a a))
  calc
    Y i j = (Y i a * Y j a) / Y a a := (eq_div_iff ha).2 he
    _ = Y i a * (Y j a / Y a a) := mul_div_assoc _ _ _
    _ = Y a a * ((Y i a / Y a a) * (Y j a / Y a a)) := by
      rw [← mul_assoc, mul_comm (Y a a) (Y i a / Y a a),
        div_mul_cancel₀ _ ha]

theorem quadratic_chart_on_input (x : ι → F) (a : ι)
    (ha : x a ≠ 0) (i : ι) :
    chartRead (quadraticRegister x) a i = x i / x a := by
  change (x i*x a)/(x a*x a) = x i/x a
  apply (div_eq_div_iff (mul_ne_zero ha ha) ha).2
  ring

/-- Exact characterization of projective points in the quadratic register:
a nonzero compatible register is a scalar times the square of a normalized
coordinate vector, and conversely. No square-root extraction is needed. -/
theorem quadratic_projective_presentation (Y : ι → ι → F) :
    (quadraticCompatible Y ∧ ∃ i j, Y i j ≠ 0) ↔
      ∃ (a : ι) (x : ι → F) (t : F), x a = 1 ∧ t ≠ 0 ∧
        ∀ i j, Y i j = t * quadraticRegister x i j := by
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨a,ha⟩ := quadratic_diagonal_chart Y h hn
    refine ⟨a, chartRead Y a, Y a a, ?_, ha, ?_⟩
    · exact div_self ha
    · exact quadratic_chart_reconstruct Y h a ha
  · rintro ⟨a,x,t,hx,ht,hY⟩
    refine ⟨?_, a,a,?_⟩
    · constructor
      · intro i j
        rw [hY i j, hY j i]
        simp only [quadraticRegister]
        ring
      · intro i j b
        rw [hY i j, hY b b, hY i b, hY b j]
        simp only [quadraticRegister]
        ring
    · simpa [hY a a, quadraticRegister, hx] using ht

end Quadratic

/-- Equality of projective points is exactly the vanishing of every
cross determinant of the two nonzero coordinate registers. -/
theorem projective_diagonal_iff {ι : Type*} {F : Type*} [Field F]
    (x y : ι → F) (hx : ∃ a, x a ≠ 0) (hy : ∃ a, y a ≠ 0) :
    (∀ i j, x i * y j = x j * y i) ↔
      ∃ t : F, t ≠ 0 ∧ ∀ i, y i = t * x i := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hx
    have hya : y a ≠ 0 := by
      intro h0
      obtain ⟨b, hb⟩ := hy
      have hh := h a b
      rw [h0, mul_zero] at hh
      exact (mul_ne_zero ha hb) hh
    refine ⟨y a / x a, div_ne_zero hya ha, ?_⟩
    intro i
    calc
      y i = (y a * x i) / x a := (eq_div_iff ha).2 (by
        calc
          y i * x a = x a * y i := mul_comm _ _
          _ = x i * y a := h a i
          _ = y a * x i := mul_comm _ _)
      _ = (y a / x a) * x i := by
        simp only [div_eq_mul_inv]
        ring
  · rintro ⟨t, _, ht⟩ i j
    rw [ht i, ht j]
    ring

-- Repeated pair registers: each address records a binary tree of input
-- letters. At depth n it represents a word of length 2^n.
def RegisterIndex (ι : Type u) : ℕ → Type u
  | 0 => ι
  | n+1 => RegisterIndex ι n × RegisterIndex ι n

def registerWord {ι : Type u} : (n : ℕ) → RegisterIndex ι n → List ι
  | 0, a => [a]
  | n+1, w => registerWord n w.1 ++ registerWord n w.2

def registerLift {ι : Type u} {F : Type v} [CommMonoid F]
    (x : ι → F) : (n : ℕ) → RegisterIndex ι n → F
  | 0, a => x a
  | n+1, w => registerLift x n w.1 * registerLift x n w.2

theorem register_word_length {ι : Type u} (n : ℕ) (w : RegisterIndex ι n) :
    (registerWord n w).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (registerWord n w.1 ++ registerWord n w.2).length = 2^(n+1)
    rw [List.length_append, ih, ih, pow_succ]
    omega

theorem register_word_value {ι : Type u} {F : Type v} [CommMonoid F]
    (x : ι → F) (n : ℕ) (w : RegisterIndex ι n) :
    registerLift x n w = ((registerWord n w).map x).prod := by
  induction n with
  | zero => simp [registerLift, registerWord]
  | succ n ih =>
    change registerLift x n w.1 * registerLift x n w.2 =
      (((registerWord n w.1 ++ registerWord n w.2).map x).prod)
    rw [List.map_append, List.prod_append, ih, ih]

-- The inverse addressing is obtained by repeatedly halving the input word.
theorem register_address_complete {ι : Type u} (n : ℕ) (l : List ι)
    (h : l.length = 2^n) : ∃ w : RegisterIndex ι n, registerWord n w = l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => exact ⟨a,rfl⟩
      | cons b t =>
        simp only [List.length_cons, pow_zero] at h
        omega
  | succ n ih =>
    have ht : (l.take (2^n)).length = 2^n := by
      rw [List.length_take, h]
      apply min_eq_left
      rw [pow_succ]
      omega
    have hd : (l.drop (2^n)).length = 2^n := by
      rw [List.length_drop, h, pow_succ]
      omega
    obtain ⟨a,ha⟩ := ih (l.take (2^n)) ht
    obtain ⟨b,hb⟩ := ih (l.drop (2^n)) hd
    refine ⟨(a,b), ?_⟩
    change registerWord n a ++ registerWord n b = l
    rw [ha,hb,List.take_append_drop]

theorem register_projective_scaling {ι : Type u} {F : Type v} [CommMonoid F]
    (x : ι → F) (t : F) (n : ℕ) (w : RegisterIndex ι n) :
    registerLift (fun i => t*x i) n w = t^(2^n)*registerLift x n w := by
  induction n with
  | zero => simp [registerLift]
  | succ n ih =>
    change registerLift (fun i => t*x i) n w.1 *
        registerLift (fun i => t*x i) n w.2 =
      t^(2^(n+1))*(registerLift x n w.1 * registerLift x n w.2)
    rw [ih,ih,pow_succ,pow_mul,pow_two]
    ac_rfl

/-- Homogeneous monomials of any smaller degree are lifted by padding with
a single chart letter. The address itself is obtained by recursive halving. -/
theorem register_pad_word {ι : Type u} {F : Type v} [CommMonoid F]
    (n : ℕ) (l : List ι) (hl : l.length ≤ 2^n) (a : ι) :
    ∃ w : RegisterIndex ι n, ∀ x : ι → F,
      registerLift x n w = (l.map x).prod * (x a)^(2^n-l.length) := by
  let k := 2^n-l.length
  have hp : (l ++ List.replicate k a).length = 2^n := by
    rw [List.length_append, List.length_replicate]
    dsimp [k]
    omega
  obtain ⟨w,hw⟩ := register_address_complete n _ hp
  refine ⟨w, ?_⟩
  intro x
  have hr (m : ℕ) : ((List.replicate m a).map x).prod = (x a)^m := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih, pow_succ, mul_comm]
  rw [register_word_value, hw, List.map_append, List.prod_append, hr]

-- Imposing all chart paddings is equivalent to the original equation on a
-- nonzero projective vector; this is the exact readout, not an approximation.
theorem register_padding_iff {ι : Type u} {F : Type v} [Field F]
    (x : ι → F) (z : F) (k : ℕ) (hx : ∃ a, x a ≠ 0) :
    (∀ a, z*(x a)^k = 0) ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hx
    exact (mul_eq_zero.mp (h a)).resolve_right (pow_ne_zero _ ha)
  · intro h a
    simp [h]

-- A cubic fourfold equation, for example, already becomes quadratic in
-- the pair registers after a single chart padding.
theorem cubic_register_readout {ι : Type u} {F : Type v}
    [Fintype ι] [Field F] (x : ι → F) (a : ι) :
    (∑ i, quadraticRegister x i i * quadraticRegister x i a) =
      (∑ i, (x i)^3)*x a := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [quadraticRegister]
  ring

theorem cubic_register_presentation {ι : Type u} {F : Type v}
    [Fintype ι] [Field F] (x : ι → F) (hx : ∃ a, x a ≠ 0) :
    (∀ a, (∑ i, quadraticRegister x i i * quadraticRegister x i a) = 0) ↔
      (∑ i, (x i)^3) = 0 := by
  simpa only [cubic_register_readout, pow_one] using
    (register_padding_iff x (∑ i, (x i)^3) 1 hx)

/-- The projective change of presentation transports the actual cycle-image
equality, via the commuting maps on both cycles and cohomology. -/
theorem cycle_image_transport
    {A B V W : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (u : V ≃ₗ[ℚ] W) (v : A ≃ₗ[ℚ] B)
    (cl : A →ₗ[ℚ] V) (cl' : B →ₗ[ℚ] W)
    (K : Submodule ℚ V) (L : Submodule ℚ W)
    (hc : ∀ a, u (cl a) = cl' (v a))
    (hk : ∀ x, x ∈ K ↔ u x ∈ L) :
    LinearMap.range cl = K ↔ LinearMap.range cl' = L := by
  have hm (x : V) : x ∈ LinearMap.range cl ↔ u x ∈ LinearMap.range cl' := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨v a, (hc a).symm.trans (congrArg u ha)⟩
    · rintro ⟨b,hb⟩
      refine ⟨v.symm b, u.injective ?_⟩
      rw [hc, LinearEquiv.apply_symm_apply, hb]
  constructor
  · intro h
    ext y
    obtain ⟨x,rfl⟩ := u.surjective y
    calc
      u x ∈ LinearMap.range cl' ↔ x ∈ LinearMap.range cl := (hm x).symm
      _ ↔ x ∈ K := by rw [h]
      _ ↔ u x ∈ L := hk x
  · intro h
    ext x
    calc
      x ∈ LinearMap.range cl ↔ u x ∈ LinearMap.range cl' := hm x
      _ ↔ u x ∈ L := by rw [h]
      _ ↔ x ∈ K := (hk x).symm

#print axioms native_det_in_field
#print axioms native_pair_roundtrip
#print axioms quadratic_register_tick
#print axioms quadratic_register_compatible
#print axioms quadratic_diagonal_chart
#print axioms quadratic_chart_reconstruct
#print axioms quadratic_chart_on_input
#print axioms quadratic_projective_presentation
#print axioms register_word_length
#print axioms register_word_value
#print axioms register_address_complete
#print axioms register_projective_scaling
#print axioms register_pad_word
#print axioms register_padding_iff
#print axioms cubic_register_readout
#print axioms cubic_register_presentation
#print axioms projective_diagonal_iff
#print axioms cycle_image_transport

end UDG.HodgeAudit
