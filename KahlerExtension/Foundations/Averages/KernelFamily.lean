module

public import KahlerExtension.Foundations.Weak.Kernel
public import KahlerExtension.Foundations.Averages.SlideRange
public import KahlerExtension.Foundations.Averages.SlideLower

/-!
# Radial averages at shrinking radii

To recover the representative in Lemma 3.4(b), the radii can
be chosen before the function. Normalization is for the given Haar measure.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

/-- A nonnegative, normalized smooth kernel invariant under a common phase. -/
def IsAverageKernel (μ : Measure E) (r : ℝ) (k : E → ℝ) : Prop :=
  0 < r ∧ ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ tsupport k ⊆ closedBall (0 : E) r ∧
  (∀ z, 0 ≤ k z) ∧ (∫ y, k y ∂μ) = 1 ∧ ∀ a : ℂ, ‖a‖ = 1 → ∀ y : E, k (a • y) = k y

/-- For every `R` > 0 there is a sequence of radii ρₙ ≤ R tending to zero, with smooth averaging
kernels supported in the closed balls of radius ρₙ. The choice depends only on the measure and on
`R`. -/
theorem kernel_family (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R) :
    ∃ ρ : ℕ → ℝ, ∃ K : ℕ → E → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n, ρ n ≤ R ∧ IsAverageKernel μ (ρ n) (K n) := by
  let ρ : ℕ → ℝ := fun n => min R (((n : ℝ) + 1)⁻¹)
  have hr (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  have hlim : Tendsto ρ atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _)
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose K hK using fun n => exists_positive_kernel μ (hr n)
  exact ⟨ρ, K, hlim, fun n => ⟨min_le_left _ _, hr n, hK n⟩⟩

end KahlerExtension
