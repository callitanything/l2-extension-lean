module

public import KahlerExtension.Foundations.Weak.Classical
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Real smoothness of holomorphic functions

On an open set each holomorphic function equals a smoothing near
every point. This is used for the smooth normal equations of Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {f : E → ℂ}

/-- A holomorphic function on an open subset of a finite-dimensional complex inner product space
is smooth there as a function of real variables. -/
theorem holomorphic_contDiffOn (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    ContDiffOn ℝ ∞ f D := by
  have hw := weakCR_of_holomorphic (μ := complexVolume E) hD hf
  intro x hx
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hD x hx
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall x (3 * r)
  have hKD : K ⊆ D := by
    apply (closedBall_subset_ball (by dsimp [r]; linarith)).trans hεD
  have hsmall : ball x (3 * r) ⊆ K := ball_subset_closedBall
  obtain ⟨hi, hw'⟩ := hw.truncate (K := K) (isCompact_closedBall x (3 * r)) hKD hsmall
  obtain ⟨k, hk, hc, hks, _, hkint, hkrot⟩ := exists_positive_kernel (complexVolume E) hr
  have hrep (g : E → ℂ) (z : E) (hg : DifferentiableOn ℂ g (closedBall z r)) :
      convolution k g (ContinuousLinearMap.lsmul ℝ ℝ) (complexVolume E) z = g z := by
    have hmean := circleAverage_integral_rotate (μ := complexVolume E) hk.continuous hks hg
    have hconst : Real.circleAverage (fun a : ℂ => ∫ y, k y • g (z - a • y) ∂complexVolume E) 0 1 =
        ∫ y, k y • g (z - y) ∂complexVolume E := by
      apply Real.circleAverage_const_on_circle
      intro a ha
      have han : ‖a‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha
      have hrot := integral_rotate (complexVolume E) (fun y => k y • g (z - y)) han
      simpa only [hkrot a han] using hrot
    rw [hkint, one_smul] at hmean
    rw [convolution_def]
    change (∫ y, k y • g (z - y) ∂complexVolume E) = g z
    exact hconst.symm.trans hmean
  let G := convolution k (K.indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) (complexVolume E)
  have hG : ContDiff ℝ ∞ G := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hi
  have hae := hw'.ae_eq_convolution hr hi hk.continuous hc hrep
  have hae' : f =ᵐ[(complexVolume E).restrict (ball x r)] G := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzb
    have hzK : z ∈ K := by
      have hh : dist z x < r := hzb
      change dist z x ≤ 3 * r
      linarith
    simpa [G, hzK] using hz
  have hsub : ball x r ⊆ D := (ball_subset_ball (by linarith : r ≤ 3 * r)).trans (hsmall.trans hKD)
  have heq : EqOn f G (ball x r) := Measure.eqOn_open_of_ae_eq hae' isOpen_ball
    (hf.continuousOn.mono hsub) hG.continuous.continuousOn
  have hev : f =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact heq hz
  exact (hG.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

end KahlerExtension
