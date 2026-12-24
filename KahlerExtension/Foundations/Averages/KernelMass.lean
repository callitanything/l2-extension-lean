module

public import KahlerExtension.Foundations.Averages.KernelFamily

/-!
# Mass of a smoothed coefficient

Normalization preserves the integral in the smooth approximation
for the slice argument of Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} {x : E}
  {r : ℝ} {k : E → ℝ} {K : ℕ → E → ℝ} {ρ : ℕ → ℝ}

/-- The convolution of an integrable function with an averaging kernel is integrable and has the
same integral. -/
theorem IsAverageKernel.mass (h : IsAverageKernel μ r k) (hu : Integrable u μ) :
    Integrable (slide μ u k) μ ∧ (∫ z, slide μ u k z ∂μ) = ∫ z, u z ∂μ := by
  have hk : Integrable k μ := h.2.1.continuous.integrable_of_hasCompactSupport h.2.2.1
  change Integrable (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] k) μ ∧
    (∫ z, (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] k) z ∂μ) = ∫ z, u z ∂μ
  refine ⟨hu.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hk, ?_⟩
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu hk, h.2.2.2.2.2.1]
  simp

/-- For a locally integrable function u, the convolutions with averaging kernels whose radii tend to
zero converge to `u x` at every point `x` where u is continuous. -/
theorem IsAverageKernel.tendsto_at (hu : LocallyIntegrable u μ)
    (hr : Tendsto ρ atTop (𝓝 0)) (hK : ∀ n, IsAverageKernel μ (ρ n) (K n)) (hx : ContinuousAt u x) :
    Tendsto (fun n => slide μ u (K n) x) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (by positivity)
  have hsmall : ∀ᶠ n in atTop, ρ n < δ := hr.eventually (eventually_lt_nhds hδ)
  filter_upwards [hsmall] with n hn
  have hball : closedBall x (ρ n) ⊆ ball x δ := closedBall_subset_ball hn
  have hb : ∀ z ∈ closedBall x (ρ n), u z ∈ Icc (u x - ε / 2) (u x + ε / 2) := by
    intro z hz
    have hh := hδbound (hball hz)
    rw [Real.dist_eq, abs_sub_lt_iff] at hh
    constructor <;> linarith [hh.1, hh.2]
  have hk := hK n
  have hh := slide_range hu hk.2.1.continuous hk.2.2.1 hk.2.2.2.1
    hk.2.2.2.2.1 hk.2.2.2.2.2.1 hb
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hh.1, hh.2]

end KahlerExtension
