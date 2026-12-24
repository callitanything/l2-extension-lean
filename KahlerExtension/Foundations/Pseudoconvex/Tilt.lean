module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regular levels by affine perturbation

A critical level after an affine tilt is an image point of a smooth
map into a space of one higher real dimension. This provides defining
functions with a regular zero level in the reduction of Lemma 2.3.
-/

public section

noncomputable section

open Set Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {r : ℝ}

/-- Let `u` be a real function of class `C²` on a finite-dimensional real normed space. For every
level `c` and `r > 0` there are a linear functional `l` of norm less than `r` and a level `t`
within `r` of `c` such that the derivative of `u - l` is nonzero at each point where
`u - l = t`. -/
theorem exists_regular_tilt (hu : ContDiff ℝ 2 u) (c : ℝ) (hr : 0 < r) :
    ∃ (l : E →L[ℝ] ℝ) (t : ℝ), ‖l‖ < r ∧ |t - c| < r ∧
      ∀ x, u x - l x = t → fderiv ℝ u x ≠ l := by
  let J := fun z => (fderiv ℝ u z, u z - fderiv ℝ u z z)
  have hj : Differentiable ℝ J := by
    have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    exact hdu.prodMk ((hu.differentiable (by norm_num)).sub (hdu.clm_apply differentiable_id))
  have hdim : finrank ℝ E < finrank ℝ ((E →L[ℝ] ℝ) × ℝ) := by
    have hclm : finrank ℝ (E →ₗ[ℝ] ℝ) = finrank ℝ (E →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap.finrank_eq
    rw [finrank_prod, ← hclm, finrank_linearMap_self, finrank_self]
    omega
  have h := hj.dense_compl_range_of_finrank_lt_finrank hdim
  obtain ⟨⟨l,t⟩, hnot, hdist⟩ := Metric.mem_closure_iff.mp (h (0, c)) r hr
  rw [Prod.dist_eq, max_lt_iff] at hdist
  refine ⟨l, t, by simpa using hdist.1, ?_, ?_⟩
  · simpa [Real.dist_eq, abs_sub_comm] using hdist.2
  · intro x hx heq
    apply hnot
    exact ⟨x, Prod.ext heq (by simpa [J, heq] using hx)⟩

end KahlerExtension
