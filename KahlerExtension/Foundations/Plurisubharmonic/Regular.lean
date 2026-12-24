module

public import KahlerExtension.Foundations.Plurisubharmonic.BoundedAverage
public import KahlerExtension.Foundations.Plurisubharmonic.MeanAverage
public import KahlerExtension.Foundations.Plurisubharmonic.RadialLower
public import KahlerExtension.Foundations.Plurisubharmonic.MeanLevi
public import KahlerExtension.Foundations.Plurisubharmonic.RealMeanFinite
public import KahlerExtension.Foundations.Weak.Kernel

/-!
# Local smooth regularizations with nonnegative Levi form

For Lemma 6.1 a single radius can be used on each compact set.
Domination of the original function comes from rotation invariance,
while the Levi sign follows from the translated circle inequalities.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {r : ℝ}

/-- Let `u` be a bounded measurable real function that is plurisubharmonic on the open set `U`,
and let `r > 0`. There is a smooth function `f` on the whole space such that `u x ≤ f x` and the
Levi form of `f` at `x` is nonnegative whenever `closedBall x (2 r) ⊆ U`, and such that every
upper bound for `u` on `closedBall x r` is an upper bound for `f x`. -/
theorem IsPSHOn.exists_regularization (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (h : IsPSHOn (fun z => (u z : EReal)) U) (hU : IsOpen U)
    (hm : Measurable u) {C : ℝ} (hb : ∀ z, ‖u z‖ ≤ C) (hr : 0 < r) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, closedBall x (2 * r) ⊆ U → u x ≤ f x ∧ ∀ v, 0 ≤ leviValue f x v) ∧
      (∀ x (M : ℝ), (∀ z ∈ closedBall x r, u z ≤ M) → f x ≤ M) := by
  obtain ⟨k, hk, hkc, hks, hkn, hki, hkr⟩ := exists_positive_kernel μ hr
  let f : E → ℝ := smoothAverage μ k u
  have hf : ContDiff ℝ ∞ f := bounded_average_contDiff hk hkc hm hb
  have hbound : ∀ z ∈ U, u z ≤ C := by
    intro z hz
    exact (le_abs_self (u z)).trans (by simpa [Real.norm_eq_abs] using hb z)
  have hconv : f = k ⋆[lsmul ℝ ℝ, μ] u := by
    funext z
    simp [f, smoothAverage, convolution_def]
  refine ⟨f, hf, ?_, ?_⟩
  · intro x hx
    constructor
    · rw [hconv]
      apply le_rotational_average hk.continuous hkc hkn hks hki hkr hm hb
      intro w hw
      apply real_circle_le hU h hbound
      intro a ha
      apply hx
      have hnorm : ‖a • w‖ ≤ r := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg w) ha).trans hw
      simpa [mem_closedBall, dist_eq_norm] using (show ‖a • w‖ ≤ 2 * r by linarith)
    · intro v
      apply leviValue_nonneg_of_small_means (hf.contDiffAt.of_le (by simp)) hr
      intro w hw
      rw [hconv]
      apply circleShift_average hk.continuous hkc hkn hm hb w
      intro y hy
      apply real_circle_le hU h hbound
      intro a ha
      apply hx
      have hy' : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hks hy
      have ha' : ‖a • w‖ ≤ r := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg w) ha).trans hw.le
      have hn : ‖-y + a • w‖ ≤ 2 * r := by
        have hh := norm_add_le (-y) (a • w)
        simp only [norm_neg] at hh
        linarith
      have he : (x - y + a • w) - x = -y + a • w := by abel
      simpa only [mem_closedBall, dist_eq_norm, he] using hn
  · intro x M hx
    exact bounded_average_le hk.continuous hkc hkn hks hki hm hb hx

end KahlerExtension
