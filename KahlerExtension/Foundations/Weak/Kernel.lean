module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A normalized rotation-invariant kernel

For the local regularity argument for Lemma 3.1(b) of the manuscript
and for regularization in Lemma 6.1.
The kernel is built from the bump function of the inner product space, because the generic smooth
bump on a normed space is only known to be even, not invariant under all complex rotations.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every `r > 0` there is a nonnegative smooth function of integral one, supported in the
closed ball of radius `r` about the origin and invariant under multiplication by unit complex
numbers. -/
theorem exists_positive_kernel (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) :
    ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      tsupport k ⊆ closedBall (0 : E) r ∧ (∀ z, 0 ≤ k z) ∧
      (∫ y, k y ∂μ) = 1 ∧ ∀ a : ℂ, ‖a‖ = 1 → ∀ y : E, k (a • y) = k y := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let b := ContDiffBumpBase.ofInnerProductSpace E
  let f : E → ℝ := fun y => b.toFun 2 ((2 / r) • y)
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hb : ContDiffAt ℝ ∞ (Function.uncurry b.toFun) (2, (2 / r) • y) := b.smooth.contDiffAt (prod_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) univ_mem)
    change ContDiffAt ℝ ∞ ((Function.uncurry b.toFun) ∘ fun z : E => ((2 : ℝ), (2 / r) • z)) y
    exact hb.comp y ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (2 : ℝ)) y).prodMk (contDiffAt_const.smul contDiffAt_id))
  have hsub : tsupport f ⊆ closedBall (0 : E) r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : (2 / r : ℝ) • y ∈ Function.support (b.toFun 2) := hy
    rw [b.support 2 (by norm_num), mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hy'
    rw [mem_closedBall, dist_zero_right]
    nlinarith [div_mul_cancel₀ (2 : ℝ) (ne_of_gt hr)]
  have hcomp : HasCompactSupport f := (isCompact_closedBall (0 : E) r).of_isClosed_subset (isClosed_tsupport f) hsub
  have hnon : 0 ≤ f := fun y => (b.mem_Icc 2 _).1
  have hf0 : f 0 = 1 := by
    apply b.eq_one 2 (by norm_num)
    simp
  have hp : 0 < ∫ y, f y ∂μ := hf.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hnon (by rw [hf0]; norm_num)
  refine ⟨fun y => (∫ y, f y ∂μ)⁻¹ * f y, contDiff_const.mul hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcomp.mul_left
  · exact tsupport_mul_subset_right.trans hsub
  · intro y
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hnon y)
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ (ne_of_gt hp)
  · intro a ha y
    change (∫ y, f y ∂μ)⁻¹ * b.toFun 2 ((2 / r) • (a • y)) = _
    congr 1
    change Real.smoothTransition ((2 - ‖(2 / r : ℝ) • (a • y)‖) / (2 - 1)) =
      Real.smoothTransition ((2 - ‖(2 / r : ℝ) • y‖) / (2 - 1))
    simp [norm_smul, ha]

end KahlerExtension
