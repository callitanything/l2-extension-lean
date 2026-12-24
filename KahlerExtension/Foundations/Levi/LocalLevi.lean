module

public import KahlerExtension.Foundations.Levi.DiscTaylor
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A local formula for the circular loss

For a local smooth potential in Lemma 7.1 take the Taylor limit only
where the real deficit is a constant minus that potential. The same
formula gives the Levi form under an affine change of variables.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f u : E → ℝ}

/-- Suppose that near `x` the function u equals a constant minus a function f that is twice
continuously differentiable at `x`. The decrease of u from `x` to its mean over the circle of the
points x + a t `v` with |a| = 1, divided by t², tends to the Levi form of f as t → 0+. The radius
of this circle in `E` is t ‖v‖. -/
theorem tendsto_circle_loss (hf : ContDiffAt ℝ 2 f x) {M : ℝ}
    (heq : ∀ᶠ y in 𝓝 x, u y = M - f y) (v : E) :
    Tendsto (fun t : ℝ => (u x - circleShift u (t • v) x) / t ^ 2)
      (𝓝[>] 0) (𝓝 (leviValue f x v)) := by
  have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.continuousAt
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (heq.and hcont)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < δ := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht (ball_mem_nhds (0 : E) hδ)] with t ht
    change t • v ∈ ball (0 : E) δ at ht
    simpa only [mem_ball_zero_iff] using ht
  have hx : u x = M - f x := heq.self_of_nhds
  apply (tendsto_circleShift_levi hf v).congr'
  filter_upwards [hsmall] with t ht
  have hmem (a : Circle) : x + (a : ℂ) • (t • v) ∈ ball x δ := by
    change dist (x + (a : ℂ) • (t • v)) x < δ
    simpa [dist_eq_norm, norm_smul] using ht
  have hfun : Continuous (fun a : Circle => f (x + (a : ℂ) • (t • v))) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hmap : Continuous (fun a : Circle => x + (a : ℂ) • (t • v)) :=
      continuous_const.add (continuous_subtypeVal.smul continuous_const)
    have hfa : ContinuousAt f (x + (a : ℂ) • (t • v)) := (hδsub (hmem a)).2
    exact hfa.comp (x := a) hmap.continuousAt
  have hi := hfun.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hshift : circleShift u (t • v) x = M - circleShift f (t • v) x := by
    unfold circleShift
    calc
      _ = ∫ a : Circle, M - f (x + (a : ℂ) • (t • v)) ∂circleLaw := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun a => (hδsub (hmem a)).1)
      _ = M - ∫ a : Circle, f (x + (a : ℂ) • (t • v)) ∂circleLaw := by
        rw [integral_sub (integrable_const _) hi]
        simp
  rw [hx, hshift]
  ring

/-- The Levi form of the composition of f with a complex affine map `y ↦ a + L y`, at `z` in the
direction `v`, is the Levi form of f at the image point in the direction `L v`. -/
theorem leviValue_affine {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
    (a : E) (L : S →L[ℂ] E) (z v : S) (hf : ContDiffAt ℝ 2 f (a + L z)) :
    leviValue (fun y => f (a + L y)) z v = leviValue f (a + L z) (L v) := by
  have hg : ContDiffAt ℝ 2 (fun y : S => f (a + L y)) z := by
    apply hf.comp z
    have hm : ContDiff ℝ 2 (fun y : S => a + L y) := contDiff_const.add (L.restrictScalars ℝ).contDiff
    exact hm.contDiffAt
  apply tendsto_nhds_unique (tendsto_circleShift_levi hg v)
  have ht := tendsto_circleShift_levi hf (L v)
  convert ht using 1
  funext t
  have he : circleShift (fun y => f (a + L y)) (t • v) z =
      circleShift f (t • L v) (a + L z) := by
    unfold circleShift
    apply integral_congr_ae
    filter_upwards with b
    simp [map_add, map_smul, add_assoc]
  rw [he]

end KahlerExtension
