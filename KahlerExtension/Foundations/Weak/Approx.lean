module

public import KahlerExtension.Foundations.Weak.Swap
public import KahlerExtension.Foundations.Weak.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Identifying a regularization almost everywhere

For the regularity step of Lemma 3.1(b) of the manuscript, apply an approximate
identity to both u and its regularization by a reproducing kernel k.
For small enough bumps the two results coincide on the smaller ball.
Lebesgue differentiation on one side and continuity on the other identify
the limits. The approximating bumps need not be rotation-invariant.
-/

public section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℂ} {k : E → ℝ}
  {x : E} {r : ℝ}

/-- Let `u` be locally integrable on the whole space and satisfy the weak Cauchy–Riemann equation
on `ball x (3 r)`. Let `k` be a continuous compactly supported kernel whose convolution reproduces
at `z` every function holomorphic on `closedBall z r`. Then `u` agrees almost everywhere on
`ball x r` with its convolution with `k`. -/
theorem WeakCR.ae_eq_convolution (hr : 0 < r)
    (hw : WeakCR μ (ball x (3 * r)) u) (hu : LocallyIntegrable u μ)
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hrep : ∀ (f : E → ℂ) (z : E), DifferentiableOn ℂ f (closedBall z r) →
        (k ⋆[lsmul ℝ ℝ, μ] f) z = f z) :
    u =ᵐ[μ.restrict (ball x r)] k ⋆[lsmul ℝ ℝ, μ] u := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    { rIn := (1 / ((n : ℝ) + 1)) / 2
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith }
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa [φ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
    exact Filter.Eventually.of_forall (fun n => by simp only [φ]; ring_nf; exact le_rfl)
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) hφ hratio hu
  have hcont : Continuous (k ⋆[lsmul ℝ ℝ, μ] u) :=
    hc.continuous_convolution_left (lsmul ℝ ℝ) hk hu
  have hsmall : ∀ᶠ n in atTop, (φ n).rOut < r := hφ.eventually (Iio_mem_nhds hr)
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_ball] with z hz hzx
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) hφ hcont z
  apply tendsto_nhds_unique hz
  apply hlim.congr'
  filter_upwards [hsmall] with n hn
  have hball : ∀ y ∈ closedBall z r, closedBall y ((φ n).rOut) ⊆ ball x (3 * r) := by
    intro y hy w hw'
    have h1 : dist z x < r := hzx
    have h2 : dist y z ≤ r := hy
    have h3 : dist w y ≤ (φ n).rOut := hw'
    have ht := dist_triangle w y x
    have ht2 := dist_triangle y z x
    change dist w x < 3 * r
    linarith
  have hhol : DifferentiableOn ℂ ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) (closedBall z r) := by
    intro y hy
    exact (hw.differentiableAt_convolution hu (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed (by rw [(φ n).tsupport_normed_eq]) (hball y hy)).differentiableWithinAt
  have heq := hrep ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z hhol
  have hswap := convolution_kernel_comm (μ := μ) (l := (φ n).normed μ) hk hc ((φ n).contDiff_normed (n := 1) (μ := μ)).continuous
    (φ n).hasCompactSupport_normed hu
  rw [hswap] at heq
  exact heq

end KahlerExtension
