module

public import KahlerExtension.Foundations.Levi.DiscTaylor

/-!
# Nonnegative Levi form from local circular means

Use small circles to test the sign of the Levi form of a smooth
regularization in Lemma 6.1.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E → ℝ}

/-- Let `u` be of class `C²` at `x`. If the submean inequality at `x` holds on the circles with
radius vector `t v` for all sufficiently small `t > 0`, then the Levi form of `u` at `x` is
nonnegative in the direction `v`. -/
theorem leviValue_nonneg_of_circle {x : E} (h : ContDiffAt ℝ 2 u x) (v : E)
    (hmean : ∀ᶠ t in 𝓝[>] (0 : ℝ), u x ≤ circleShift u (t • v) x) :
    0 ≤ leviValue u x v := by
  apply ge_of_tendsto (tendsto_circleShift_levi h v)
  filter_upwards [hmean] with t ht
  exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)

/-- Let `u` be of class `C²` at `x`. If the submean inequality at `x` holds on every circle with
radius vector shorter than some `r > 0`, then the Levi form of `u` at `x` is nonnegative in every
direction. -/
theorem leviValue_nonneg_of_small_means {x : E} (h : ContDiffAt ℝ 2 u x)
    {r : ℝ} (hr : 0 < r) (hmean : ∀ v : E, ‖v‖ < r → u x ≤ circleShift u v x)
    (v : E) : 0 ≤ leviValue u x v := by
  apply leviValue_nonneg_of_circle h v
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have ht' : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt : ContinuousAt (fun t : ℝ => t • v) 0).tendsto
    exact ht'.mono_left nhdsWithin_le_nhds
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ Metric.ball (0 : E) r :=
    ht.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [hv] with t ht
  apply hmean
  simpa only [Metric.mem_ball, dist_zero_right] using ht

end KahlerExtension
