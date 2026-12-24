module

public import KahlerExtension.Foundations.Obstacle.UpperCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A norm estimate by polarization

To bound the Hessian in Lemma 2.2 it suffices to control
its real diagonal. The mixed estimate is uniform in the basis.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Set E} {C : ℝ}
  {P : E →L[ℝ] E →L[ℝ] ℝ}

/-- A symmetric real bilinear form `P` with `|P v v| ≤ C ‖v‖²` for all `v` has operator norm at
most `C`. -/
theorem bilinear_norm_of_diagonal (hC : 0 ≤ C) (hs : ∀ v w, P v w = P w v)
    (hP : ∀ v, |P v v| ≤ C * ‖v‖ ^ 2) : ‖P‖ ≤ C := by
  have hunit (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |P v w| ≤ C := by
    have hp := hP (v + w)
    have hm := hP (v - w)
    have hp1 := (abs_le.mp hp).2
    have hm1 := (abs_le.mp hm).1
    have hp2 := (abs_le.mp hp).1
    have hm2 := (abs_le.mp hm).2
    have hpar := parallelogram_law_with_norm ℂ v w
    rw [hv, hw] at hpar
    have he : P (v + w) (v + w) - P (v - w) (v - w) = 4 * P v w := by
      simp [map_add, map_sub, add_apply, sub_apply, hs v w]
      ring
    apply abs_le.mpr
    constructor <;> nlinarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro w hw
  simpa only [Real.norm_eq_abs] using hunit v w hv hw

end KahlerExtension
