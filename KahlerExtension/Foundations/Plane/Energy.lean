module

public import KahlerExtension.Foundations.Current.TestValue
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# First derivatives on a complex two-plane

For Lemma 6.1, the four scalar tests for closedness give a symmetric
positive semidefinite pairing of real covectors. The frame may degenerate.
All formulas are pointwise. The factor two cancels in the estimates.
-/

@[expose] public section

noncomputable section

open Complex Set

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient of a product of first derivatives with a real form
on the frame a, ia, b, ib. The convention omits the factor one half of dᶜ. -/
def planeEnergy (T : E →L[ℂ] E) (a b : E) (l m : E →L[ℝ] ℝ) : ℝ :=
  m b * cyclicValue l T a (I • a) b +
  m (I • b) * cyclicValue l T a (I • a) (I • b) +
  m a * cyclicValue l T b (I • b) a +
  m (I • a) * cyclicValue l T b (I • b) (I • a)

/-- A vector representing the alternating two by two minors of a covector. -/
def planeVector (a b : E) (l : E →L[ℝ] ℝ) : E :=
  l a • b - l (I • a) • (I • b) - l b • a + l (I • b) • (I • a)

variable (T : E →L[ℂ] E) (a b : E) (l m : E →L[ℝ] ℝ)

/-- The pairing `planeEnergy` of two covectors is the real two-form of `T` on the vector of the
first covector and i times the vector of the second, where the vectors are given by
`planeVector`. -/
theorem planeEnergy_eq_form :
    planeEnergy T a b l m = realTwoForm T (planeVector a b l) (I • planeVector a b m) := by
  simp [planeEnergy, cyclicValue, planeVector, realTwoForm, ← Complex.coe_smul,
    map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.mul_im, Complex.mul_re]
  ring

/-- The pairing `planeEnergy` is symmetric in the two covectors. -/
theorem planeEnergy_comm :
    planeEnergy T a b l m = planeEnergy T a b m l := by
  rw [planeEnergy_eq_form, planeEnergy_eq_form]
  simp [realTwoForm, map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]
  ring

/-- On the diagonal `planeEnergy` is twice the quadratic form of `T` at the vector
`planeVector a b l`. -/
theorem planeEnergy_self :
    planeEnergy T a b l l = 2 * formValue T (planeVector a b l) := by
  rw [planeEnergy_eq_form, realTwoForm_j]

/-- The Cauchy-Schwarz inequality for `planeEnergy` with a nonnegative form. -/
theorem planeEnergy_cauchy (hp : ∀ x : E, 0 ≤ formValue T x) :
    planeEnergy T a b l m ^ 2 ≤ planeEnergy T a b l l * planeEnergy T a b m m := by
  have hpoly (t : ℝ) :
      planeEnergy T a b (t • l + m) (t • l + m) =
        planeEnergy T a b l l * (t * t) +
          (2 * planeEnergy T a b l m) * t + planeEnergy T a b m m := by
    have hc := planeEnergy_comm T a b l m
    simp [planeEnergy, cyclicValue] at hc ⊢
    linear_combination -t * hc
  have hnon (t : ℝ) : 0 ≤ planeEnergy T a b l l * (t * t) +
      (2 * planeEnergy T a b l m) * t + planeEnergy T a b m m := by
    rw [← hpoly, planeEnergy_self]
    exact mul_nonneg (by norm_num) (hp _)
  have hdis := discrim_le_zero hnon
  unfold discrim at hdis
  nlinarith

end KahlerExtension
