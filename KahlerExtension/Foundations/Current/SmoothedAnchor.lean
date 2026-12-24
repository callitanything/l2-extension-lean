module

public import KahlerExtension.Foundations.Current.DiagonalBounds

/-!
# A uniform bound near an interior center

Fix a compact ball of the original domain before smoothing in
Lemma 7.1. Every sufficiently local average respects the same bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x p : E} {k : E → ℝ}
  {A : E → E →L[ℂ] E} {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {B : ℝ}

/-- If the diagonal coefficients of a nonnegative form are at most `B` ‖v‖² on the closed ball of
radius `R` about `p`, then their averages with a kernel of radius `r` satisfy the same bound at
every `x` whose closed `r`-ball lies in that ball. -/
theorem smooth_diagonal_ball (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (hD : IsOpen D) (hU : IsOpen U)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hbd : ∀ z ∈ closedBall p R, ∀ v, localDiagonal U D A v z ≤ B * ‖v‖ ^ 2)
    (hk : IsAverageKernel μ r k)
    (hx : closedBall x r ⊆ closedBall p R) (v : E) :
    slide μ (localDiagonal U D A v) k x ≤ B * ‖v‖ ^ 2 := by
  obtain ⟨hr, hkC, hkc, hks, hkn, hkI, hkrot⟩ := hk
  have hli : LocallyIntegrable (localDiagonal U D A v) μ :=
    (diagonal_integrable hi hU hD v).locallyIntegrable
  have hb : ∀ z ∈ closedBall x r, localDiagonal U D A v z ∈ Icc (0 : ℝ) (B * ‖v‖ ^ 2) := by
    intro z hz
    exact ⟨localDiagonal_nonneg hp U v z, hbd z (hx hz) v⟩
  exact (slide_range hli hkC.continuous hkc hks hkn hkI hb).2

end KahlerExtension
