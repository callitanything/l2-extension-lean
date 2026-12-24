module

public import KahlerExtension.Foundations.Plurisubharmonic.MeanLevi

/-!
# A local minimum test for the Levi form

The annular comparison used for Lemma 2.2 only needs the sign
in one direction at an interior minimum.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ}

/-- At a local minimum a function that is twice continuously differentiable at this point has
nonnegative Levi form in every direction. -/
theorem leviValue_nonneg_at_min {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hl : ∀ᶠ z in 𝓝 x, f x ≤ f z) (v : E) :
    0 ≤ leviValue f x v := by
  have hn : ∀ᶠ z in 𝓝 x, (f x ≤ f z) ∧ ContDiffAt ℝ 2 f z := hl.and (hf.eventually (by norm_num))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hn
  apply leviValue_nonneg_of_small_means hf hr _ v
  intro w hw
  have hmem (a : Circle) : x + (a : ℂ) • w ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simpa using hw
  have hcont : Continuous (fun a : Circle => f (x + (a : ℂ) • w)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hfa := ((hrsub (hmem a)).2).continuousAt
    have hg : Continuous (fun a : Circle => x + (a : ℂ) • w) :=
      continuous_const.add (continuous_subtypeVal.smul continuous_const)
    exact ContinuousAt.comp (f := fun a : Circle => x + (a : ℂ) • w) (x := a) hfa hg.continuousAt
  unfold circleShift
  have hle : (∫ _ : Circle, f x ∂circleLaw) ≤
      ∫ a : Circle, f (x + (a : ℂ) • w) ∂circleLaw := by
    apply integral_mono (integrable_const _) (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro a
    exact (hrsub (hmem a)).1
  simpa using hle

end KahlerExtension
