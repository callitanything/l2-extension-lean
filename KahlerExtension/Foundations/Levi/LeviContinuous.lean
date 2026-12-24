module

public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Dependence of the Levi form on point and direction

The strict positivity at a contact point in Lemma 5.6 has
to survive changes in both the base point and the complex plane.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E → ℝ} {p : E}

/-- If u is twice continuously differentiable at `p`, then its Levi form is jointly continuous in
the point and the direction at (p, w). -/
theorem leviValue_continuousAt (hu : ContDiffAt ℝ 2 u p) (w : E) :
    ContinuousAt (fun q : E × E => leviValue u q.1 q.2) (p, w) := by
  have hH : ContinuousAt (fderiv ℝ (fderiv ℝ u)) p := by
    exact ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hHp : ContinuousAt (fun q : E × E => fderiv ℝ (fderiv ℝ u) q.1) (p, w) :=
    hH.comp continuousAt_fst
  have hv : ContinuousAt (fun q : E × E => q.2) (p, w) := continuousAt_snd
  have hi : ContinuousAt (fun q : E × E => Complex.I • q.2) (p, w) :=
    continuousAt_const.smul hv
  unfold leviValue secondReal
  exact (((hHp.clm_apply hv).clm_apply hv).add ((hHp.clm_apply hi).clm_apply hi)).div_const 4

end KahlerExtension
