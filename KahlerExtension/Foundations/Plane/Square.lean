module

public import KahlerExtension.Foundations.Plane.Hessian
public import KahlerExtension.Foundations.Plane.Energy
public import KahlerExtension.Foundations.Levi.LeviSquare

/-!
# Energy controlled by a square

The smooth identity from Lemma 3.4(a) gives the estimate for
cutoffs in Lemma 6.1(b). The first term has coefficient two in
the product rule, independently of the normalizations of both sides.
-/

public section

noncomputable section

open Complex Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem fderiv_square_second {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z) :
    fderiv ℝ (fderiv ℝ (fun x => u x ^ 2)) z =
      (2 * u z) • fderiv ℝ (fderiv ℝ u) z +
        ((2 : ℝ) • fderiv ℝ u z).smulRight (fderiv ℝ u z) := by
  have heq : (fderiv ℝ (fun x => u x ^ 2)) =ᶠ[𝓝 z]
      (fun x => (2 * u x) • fderiv ℝ u x) := by
    filter_upwards [hu.eventually (by norm_num)] with x hx
    rw [fderiv_fun_pow 2 (hx.differentiableAt (by norm_num))]
    simp [nsmul_eq_mul]
  have hdu : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [heq.fderiv_eq, fderiv_fun_smul (hdu.const_mul 2) hdf,
    fderiv_const_mul hdu (2 : ℝ)]

/-- The Levi form of u² in the direction `v` is 2u times the Levi form of u plus half the sum of the
squared derivatives of u in the directions `v` and `iv`. -/
theorem leviValue_square {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z) (v : E) :
    leviValue (fun x => u x ^ 2) z v = 2 * u z * leviValue u z v +
      ((fderiv ℝ u z v) ^ 2 + (fderiv ℝ u z (I • v)) ^ 2) / 2 := by
  unfold leviValue secondReal
  rw [fderiv_square_second hu]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The density `planeLevi` of u² is 2u times that of u plus twice the energy `planeEnergy` of the
derivative of u. -/
theorem planeLevi_square (T : E →L[ℂ] E) (a b : E)
    {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z) :
    planeLevi T a b (fun x => u x ^ 2) z = 2 * u z * planeLevi T a b u z +
      2 * planeEnergy T a b (fderiv ℝ u z) (fderiv ℝ u z) := by
  unfold planeLevi planeHessian planeEnergy cyclicValue
  rw [fderiv_square_second hu]
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- If the form is nonnegative, and u is nonnegative with nonnegative Levi form at `z`, then twice
the energy of the derivative of u at `z` is at most the density `planeLevi` of u². -/
theorem planeEnergy_le_square (T : E →L[ℂ] E) (hp : ∀ x : E, 0 ≤ formValue T x)
    (a b : E) {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z) (hz : 0 ≤ u z)
    (hl : ∀ v, 0 ≤ leviValue u z v) :
    2 * planeEnergy T a b (fderiv ℝ u z) (fderiv ℝ u z) ≤
      planeLevi T a b (fun x => u x ^ 2) z := by
  rw [planeLevi_square T a b hu]
  have hnon : 0 ≤ planeLevi T a b u z := by
    apply planeHessian_nonneg T a b _ hp
    intro v
    have hh := hl v
    change 0 ≤ ((fderiv ℝ (fderiv ℝ u) z v v) +
      (fderiv ℝ (fderiv ℝ u) z (I • v) (I • v))) / 4 at hh
    linarith
  have hh : 0 ≤ 2 * u z * planeLevi T a b u z :=
    mul_nonneg (mul_nonneg (by norm_num) hz) hnon
  linarith

end KahlerExtension
