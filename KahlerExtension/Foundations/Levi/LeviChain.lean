module

public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Real compositions of Levi forms

For the two test sequences in Lemma 6.1, the second derivative
of the outer profile multiplies a nonnegative term.
-/

public section

noncomputable section

open Complex Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The chain rule for the Levi form of f ∘ u with a function f of one real variable: f′(u) times
the Levi form of u, plus f″(u) times a quarter of the sum of the squared derivatives of u in the
directions `v` and `iv`. -/
theorem leviValue_comp {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (u z)) (v : E) :
    leviValue (f ∘ u) z v = deriv f (u z) * leviValue u z v +
      deriv (deriv f) (u z) *
      ((fderiv ℝ u z v) ^ 2 + (fderiv ℝ u z (I • v)) ^ 2) / 4 := by
  have hdu : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfder : DifferentiableAt ℝ (deriv f) (u z) := by
    have h : ContDiffAt ℝ 1 (fun x => fderiv ℝ f x (1 : ℝ)) (u z) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    simpa only [fderiv_apply_one_eq_deriv] using h.differentiableAt (by norm_num)
  have heq : (fderiv ℝ (f ∘ u)) =ᶠ[𝓝 z]
      (fun x => (deriv f (u x)) • fderiv ℝ u x) := by
    filter_upwards [hu.eventually (by norm_num),
      hu.continuousAt.eventually (hf.eventually (by norm_num))] with x hx hy
    rw [fderiv_comp x (hy.differentiableAt (by norm_num))
      (hx.differentiableAt (by norm_num))]
    ext w
    simp [mul_comm]
  have hsecond : fderiv ℝ (fderiv ℝ (f ∘ u)) z =
      (deriv f (u z)) • fderiv ℝ (fderiv ℝ u) z +
        (deriv (deriv f) (u z) • fderiv ℝ u z).smulRight (fderiv ℝ u z) := by
    rw [heq.fderiv_eq]
    change fderiv ℝ (fun x => (deriv f ∘ u) x • fderiv ℝ u x) z = _
    rw [fderiv_fun_smul (hfder.comp z hdu) hdf, fderiv_comp z hfder hdu]
    congr 1
    ext w
    simp [mul_comm]
  unfold leviValue secondReal
  rw [hsecond]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end KahlerExtension
