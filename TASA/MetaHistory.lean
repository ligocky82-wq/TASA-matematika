import TASA.MetaReturn

namespace TASA

section MetaHistory
variable {S D C : Type*} [Ring S]
  [AddCommGroup D] [Module S D] [AddCommGroup C] [Module S C]

def MH_read (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : C →ₗ[S] C) : D →ₗ[S] D := p.comp (A.comp i)

def MH_full (A : ℕ → C →ₗ[S] C) : ℕ → C →ₗ[S] C
  | 0 => LinearMap.id
  | n+1 => (A n).comp (MH_full A n)

def MH_reduced (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) : ℕ → D →ₗ[S] D
  | 0 => LinearMap.id
  | n+1 => (MH_read i p (A n)).comp (MH_reduced i p A n)

def MH_error (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) : D :=
  p (MH_full A n (i x))-MH_reduced i p A n x

def MH_hidden (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) : C :=
  MH_full A n (i x)-i (p (MH_full A n (i x)))

theorem Meta_history_initial (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C) (x : D) :
    MH_error i p A 0 x=0 := by
  simp [MH_error,MH_full,MH_reduced,h]

theorem Meta_history_hidden_kernel (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    p (MH_hidden i p A n x)=0 :=
  residual_in_kernel i p h _

theorem Meta_history_step (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    MH_error i p A (n+1) x =
      MH_read i p (A n) (MH_error i p A n x) +
        p (A n (MH_hidden i p A n x)) := by
  simp only [MH_error,MH_full,MH_reduced,MH_read,MH_hidden,
    LinearMap.comp_apply,map_sub]
  abel

-- The hidden state has its own update; this gives an exact coupled recurrence.
theorem Meta_history_hidden_step (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    MH_hidden i p A (n+1) x =
      (A n (i (p (MH_full A n (i x))))-
        i (p (A n (i (p (MH_full A n (i x))))))) +
      (A n (MH_hidden i p A n x)-i (p (A n (MH_hidden i p A n x)))) := by
  simp only [MH_hidden,MH_full,LinearMap.comp_apply,map_sub]
  abel

-- Every kernel-preserving update descends faithfully, for every history length.
theorem Meta_history_exact (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C)
    (hk : ∀ n z, p z=0 → p (A n z)=0) (n : ℕ) (x : D) :
    MH_error i p A n x=0 := by
  induction n with
  | zero => exact Meta_history_initial i p h A x
  | succ n ih =>
    rw [Meta_history_step,ih,map_zero,
      hk n _ (Meta_history_hidden_kernel i p h A n x),add_zero]

-- With a split readout, exactness for every two-step history ending in A
-- is equivalent to kernel invariance if arbitrary intermediate states are reachable.
theorem Meta_history_return_iff (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : C →ₗ[S] C) :
    (∀ y : C, p (A (y-i (p y)))=0) ↔
      (∀ z : C, p z=0 → p (A z)=0) := by
  constructor
  · intro he z hz
    simpa [hz] using he z
  · intro hk y
    exact hk _ (residual_in_kernel i p h y)

end MetaHistory

-- K19's existing independent Pell drift is the concrete two-channel recurrence.
theorem Meta_history_Pell_drift (n : ℕ) :
    drift (n+1)=3*drift n+4*(pellPair n).2 :=
  K19_drift_step n

#print axioms Meta_history_initial
#print axioms Meta_history_hidden_kernel
#print axioms Meta_history_step
#print axioms Meta_history_hidden_step
#print axioms Meta_history_exact
#print axioms Meta_history_return_iff
#print axioms Meta_history_Pell_drift

end TASA
