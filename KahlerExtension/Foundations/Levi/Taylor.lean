module

public import KahlerExtension.Foundations.Levi.Levi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A second order estimate at a point

The mean increments in Lemma 7.1 require uniform control over all
phases. In Lemma 2.2, differentiability of the first derivative is
only needed at the point about which the estimate is made.
-/

public section

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Taylor's formula** of second order at one point. Suppose that f is differentiable near `x` and
that its derivative is differentiable at `x`. The error of the second order Taylor polynomial at `x`
is at most ε ‖h‖² for all sufficiently small `h`. -/
theorem taylor_second_bound_at {f : E → ℝ} {x : E}
    (hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hd : DifferentiableAt ℝ (fderiv ℝ f) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |f (x + h) - f x - fderiv ℝ f x h - secondReal f x h / 2| ≤ ε * ‖h‖ ^ 2 := by
  have hsmall := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt).bound hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨d, hdpos, hdsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δ d, lt_min hδ hdpos, ?_⟩
  intro h hh
  have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_left _ _)
  have hhd : ‖h‖ < d := lt_of_lt_of_le hh (min_le_right _ _)
  let H := fderiv ℝ (fderiv ℝ f) x
  let g : ℝ → ℝ := fun t => f (x + t • h) - f x - t * fderiv ℝ f x h - t ^ 2 / 2 * H h h
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • h) h - fderiv ℝ f x h - t * H h h
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • h‖ ≤ ‖h‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hf' : DifferentiableAt ℝ f (x + t • h) := hdsub (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (hpoint t ht).trans_lt hhd)
    dsimp [g, g']
    have hder := (((hf'.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).smul_const h).const_add x)).sub_const (f x)).sub
      ((hasDerivAt_id' t).mul_const (fderiv ℝ f x h))).sub
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const (H h h))
    simp only [one_smul, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hder
    have hnum : (fderiv ℝ f (x + t • h)) h - (fderiv ℝ f x) h - 2 * t * 1 / 2 * H h h =
        (fderiv ℝ f (x + t • h)) h - (fderiv ℝ f x) h - t * H h h := by ring
    rw [hnum] at hder
    convert (hder.hasDerivWithinAt (s := Icc (0 : ℝ) 1)) using 1; funext q; simp
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have hb' := hδsub (show t • h ∈ ball (0 : E) δ by
      simpa only [mem_ball_zero_iff] using (hpoint t ⟨ht.1, ht.2.le⟩).trans_lt hhδ)
    have hb'' := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (x + t • h) - fderiv ℝ f x - H (t • h)) h)
    simp only [sub_apply, map_smul, smul_apply, smul_eq_mul] at hb''
    change ‖g' t‖ ≤ ε * ‖h‖ ^ 2
    dsimp [g']
    calc
      _ ≤ ‖fderiv ℝ f (x + t • h) - fderiv ℝ f x - H (t • h)‖ * ‖h‖  := by simpa only [map_smul, sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs] using hb''
      _ ≤ (ε * ‖t • h‖) * ‖h‖ := by
        gcongr
        exact hb'
      _ ≤ ε * ‖h‖ ^ 2 := by
        calc
          _ ≤ (ε * ‖h‖) * ‖h‖ := by gcongr; exact hpoint t ⟨ht.1, ht.2.le⟩
          _ = _ := by ring
  have hres := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb
  simpa [g, secondReal, H, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hres

/-- **Taylor's formula** of second order for a function that is twice continuously differentiable at
`x`: the error is at most ε ‖h‖² for all sufficiently small `h`. -/
theorem taylor_second_bound {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |f (x + h) - f x - fderiv ℝ f x h - secondReal f x h / 2| ≤ ε * ‖h‖ ^ 2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  exact taylor_second_bound_at hnear hd hε

end KahlerExtension
