module

public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# The Levi form of a square at a zero

Only the first derivative contributes to the square term at
the point of contact in Lemma 5.6.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : E → ℝ} {p : E}

/-- At a zero `p` of u, the Levi form of u² in the direction `w` is half the sum of the squared
derivatives of u in the directions `w` and `iw`. -/
theorem leviValue_square_zero (hu : ContDiffAt ℝ 2 u p) (hz : u p = 0) (w : E) :
    leviValue (fun z => u z ^ 2) p w =
      ((fderiv ℝ u p w) ^ 2 + (fderiv ℝ u p (Complex.I • w)) ^ 2) / 2 := by
  have heq : (fderiv ℝ (fun z => u z ^ 2)) =ᶠ[𝓝 p]
      (fun z => (2 * u z) • fderiv ℝ u z) := by
    filter_upwards [hu.eventually (by norm_num)] with z hzu
    have hd := hzu.differentiableAt (by norm_num)
    rw [fderiv_fun_pow 2 hd]
    simp [nsmul_eq_mul]
  have hdu : DifferentiableAt ℝ u p := hu.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hscalar : DifferentiableAt ℝ (fun z => 2 * u z) p :=
    hdu.const_mul 2
  have hder : fderiv ℝ (fderiv ℝ (fun z => u z ^ 2)) p =
      (2 * u p) • fderiv ℝ (fderiv ℝ u) p +
        (fderiv ℝ (fun z => 2 * u z) p).smulRight (fderiv ℝ u p) := by
    rw [heq.fderiv_eq, fderiv_fun_smul hscalar hdf]
  have hs : fderiv ℝ (fun z => 2 * u z) p = (2 : ℝ) • fderiv ℝ u p := by
    simpa using (fderiv_const_mul hdu (2 : ℝ))
  unfold leviValue secondReal
  rw [hder, hs, hz]
  simp only [mul_zero, zero_smul, zero_add, ContinuousLinearMap.smulRight_apply]
  simp only [smul_apply, smul_eq_mul]
  ring

end KahlerExtension
