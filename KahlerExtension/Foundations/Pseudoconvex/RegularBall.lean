module

public import KahlerExtension.Foundations.Pseudoconvex.RegularSublevel
public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Balls with a regular defining function

The inner-domain condition for Lemma 2.3 holds for any ball of
positive radius. The defining function is a translated squared norm
minus a positive constant.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℝ}

/-- Every open ball of positive radius is a regular strict sublevel set in the sense of
`IsRegularStrictSublevel`. -/
theorem isRegularStrictSublevel_ball (x : E) (hr : 0 < r) :
    IsRegularStrictSublevel (ball x r) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let f : E → ℝ := fun z => ‖z - x‖ ^ 2 - r ^ 2
  have hn : ContDiff ℝ ∞ (fun z : E => ‖z - x‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hf : ContDiff ℝ ∞ f := hn.sub contDiff_const
  refine ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall),
    univ, f, isOpen_univ, subset_univ _, hf, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_ball, mem_ofPred_eq, mem_univ, true_and, dist_eq_norm]
    dsimp [f]
    constructor <;> intro hh <;> nlinarith [norm_nonneg (z - x)]
  · intro z hz v hv
    have hadd := leviValue_add (p := z) (hn.of_le (by simp)).contDiffAt
      ((contDiff_const.neg : ContDiff ℝ 2 (fun _ : E => -(r ^ 2))).contDiffAt) v
    have hzero : leviValue (fun _ : E => -(r ^ 2)) z v = 0 := by simp [leviValue, secondReal]
    have he : leviValue f z v = ‖v‖ ^ 2 := by
      dsimp [f]
      calc
        _ = leviValue (fun z : E => ‖z - x‖ ^ 2) z v := by
          simpa only [sub_eq_add_neg, hzero, add_zero] using hadd
        _ = _ := leviValue_norm_sub_sq x z v
    rw [he]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · intro z hz hzero hder
    have hnorm : 0 < ‖z - x‖ ^ 2 := by dsimp [f] at hzero; nlinarith [sq_pos_of_pos hr]
    have hdf : fderiv ℝ f z = (2 : ℝ) • innerSL ℝ (z - x) := by
      have hh := ((hasFDerivAt_id z).sub_const x).norm_sq
      change fderiv ℝ ((fun z : E => ‖z - x‖ ^ 2) - fun _ => r ^ 2) z = _
      rw [fderiv_sub ((hn.differentiable (by simp)) z) (differentiableAt_const _)]
      simpa [two_smul] using hh.fderiv
    rw [hdf] at hder
    have hh := congrArg (fun L : E →L[ℝ] ℝ => L (z - x)) hder
    simp only [smul_apply, smul_eq_mul, zero_apply, innerSL, LinearMap.mkContinuous₂_apply, innerₛₗ_apply_apply] at hh
    rw [real_inner_self_eq_norm_sq] at hh
    linarith

end KahlerExtension
