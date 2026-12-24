module

public import KahlerExtension.Foundations.Plane.CyclicBound
public import KahlerExtension.Foundations.Plane.Square

/-!
# Error in a modified cutoff

In Lemma 6.1(b), the derivative of the cutoff contains a factor
which goes to zero. The identity and estimate are pointwise.
-/

public section

noncomputable section

open Complex Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A pointwise bound for the error of the cutoff factor 1 - (1 - u)² in a closedness test. Let T
be nonnegative, and let u ≥ 0 have nonnegative Levi form at z. Let Z and X be the values on (a, i
a, b) of the real two-form of T wedged with the differentials of (1 - (1 - u)²) f and of f. Let H
be `planeLevi` of u² on the frame (a, b), times a number t ≥ 0 that equals 1 if f(z) ≠ 0. Then H ≥
0 and (Z - (1 - (1 - u)²) X)² ≤ 4 (1 - u)² f² `formValue T a` H at z. -/
theorem plane_test_error (T : E →L[ℂ] E) (hp : ∀ x : E, 0 ≤ formValue T x)
    (a b : E) {u f : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hf : DifferentiableAt ℝ f z) (hz : 0 ≤ u z)
    (hl : ∀ v, 0 ≤ leviValue u z v) (t : ℝ) (ht : 0 ≤ t) (he : f z ≠ 0 → t = 1) :
    let Z := cyclicValue (fderiv ℝ (fun x => (1 - (1 - u x) ^ 2) * f x) z) T a (I • a) b
    let H := t * planeLevi T a b (fun x => u x ^ 2) z
    let X := cyclicValue (fderiv ℝ f z) T a (I • a) b
    0 ≤ H ∧ (Z - (1 - (1 - u z) ^ 2) * X) ^ 2 ≤
      4 * (1 - u z) ^ 2 * (f z ^ 2 * formValue T a) * H := by
  dsimp only
  have hd : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hd' : DifferentiableAt ℝ (fun x => 1 - (1 - u x) ^ 2) z :=
    ((hd.const_sub 1).pow 2).const_sub 1
  have hderiv : fderiv ℝ (fun x => (1 - (1 - u x) ^ 2) * f x) z =
      (1 - (1 - u z) ^ 2) • fderiv ℝ f z +
        (2 * (1 - u z) * f z) • fderiv ℝ u z := by
    rw [fderiv_fun_mul hd' hf, fderiv_const_sub, fderiv_fun_pow 2 (hd.const_sub 1),
      fderiv_const_sub]
    ext v
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hidentity :
      cyclicValue (fderiv ℝ (fun x => (1 - (1 - u x) ^ 2) * f x) z) T a (I • a) b -
        (1 - (1 - u z) ^ 2) * cyclicValue (fderiv ℝ f z) T a (I • a) b =
      2 * (1 - u z) * f z * cyclicValue (fderiv ℝ u z) T a (I • a) b := by
    rw [hderiv]
    simp only [cyclicValue, add_apply, smul_apply, smul_eq_mul]
    ring
  have henergy : 0 ≤ planeEnergy T a b (fderiv ℝ u z) (fderiv ℝ u z) := by
    rw [planeEnergy_self]
    exact mul_nonneg (by norm_num) (hp _)
  have hsquare := planeEnergy_le_square T hp a b hu hz hl
  have hlevi : 0 ≤ planeLevi T a b (fun x => u x ^ 2) z := by linarith
  constructor
  · exact mul_nonneg ht hlevi
  · rw [hidentity]
    by_cases hfz : f z = 0
    · simp [hfz]
    · have hte : t = 1 := he hfz
      rw [hte, one_mul]
      have hc := cyclicValue_energy_sq T hp a b (fderiv ℝ u z)
      have hfactor : 0 ≤ 4 * (1 - u z) ^ 2 * f z ^ 2 := by positivity
      have hmult := mul_le_mul_of_nonneg_left hc hfactor
      have hpfa := hp a
      have hmult' := mul_le_mul_of_nonneg_left hsquare
        (mul_nonneg hfactor hpfa)
      nlinarith


end KahlerExtension
