import TASAAppendixX.GenerativeIso
import TASAAppendixX.AnalyticTransfer

namespace TASAAppendixX
open TASA

-- A common transition, expressed in five mutually compatible layers.
-- The new generator is derived from the Pell return condition.
theorem X_main_transition (M : ℕ) (hM : 0<M) :
    let p := nextAddress M hM
    p.Prime ∧ Nat.Coprime M p ∧
    (∀ a : ℕ, pellOccupancy (M*p) a =
      pellOccupancy M a - (if p∣a then pellOccupancy M (a/p) else 0)) ∧
    (retained (M*p)).card = (p-1)*(retained M).card ∧
    (∀ X : ℕ, countNodes (M*p) X + countNodes M (X/p) = countNodes M X) ∧
    (∀ X : ℕ, residual (M*p) X =
      (p : ℤ)*(residual M X-residual M (X/p))+
        (M.totient : ℤ)*((X%p : ℕ) : ℤ)) ∧
    rasterSeries (M*p) = rasterSeries M-dilate p (rasterSeries M) ∧
    (∀ z : ℂ, ‖z‖<1 →
      analyticRaster (M*p) z = analyticRaster M z-analyticRaster M (z^p)) ∧
    recoverSeries p (rasterSeries (M*p))=rasterSeries M := by
  let p := nextAddress M hM
  have hp : p.Prime := X9_next_prime M hM
  have hc : Nat.Coprime M p := X9_next_coprime M hM
  exact ⟨hp,hc,fun a => X7_pell_split M p a hM hp hc,
    X7_count_zoom M p hM hp hc,
    fun X => X11_count_conservation M p X hp hc,
    fun X => X11_residual_zoom M p X hp hc,
    X14_formal_split M p hp hc,
    fun z hz => X14_analytic_split_disk M p hp hc z hz,
    X14_raster_inverse M p hp hc⟩

-- The time-level realization is the original cyclic orbit, rather than a new
-- copy of the natural numbers with an unrelated operation.
theorem X_main_temporal (n : ℕ) [NeZero n] [NeZero (2*n)] :
    Nonempty (Multiplicative (ZMod n) ≃* G n) ∧
    Nonempty (Multiplicative (ZMod (2*n)) ≃* H n) ∧
    (∀ k : ℕ, halfTick (MPH_N n)^(2*k)=MPH_modP (MPH_N n)^k) :=
  ⟨⟨Psi n⟩,⟨Theta n⟩,X4_even_embedding n⟩

#print axioms X_main_transition
#print axioms X_main_temporal

end TASAAppendixX
