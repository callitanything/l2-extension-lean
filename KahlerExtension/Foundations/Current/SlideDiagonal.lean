module

public import KahlerExtension.Foundations.Current.SlideField
public import KahlerExtension.Foundations.Current.DiagonalBounds

/-!
# Diagonal of a smoothed two-form

The scalar smoothing used in Lemma 7.1 also gives the exact
diagonal of the smooth field used for the planar case of Lemma 3.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U : Set E} {A : E → E →L[ℂ] E} {k : E → ℝ}

/-- If the real two-form coefficients of `B` are the convolutions with k of those of `A`, extended
by zero outside `U` ∩ `D`, then the quadratic form of `B` in the direction `a` is the convolution of
`localDiagonal U D A a` with k. -/
theorem diagonal_of_slide {B : E → E →L[ℂ] E}
    (hB : ∀ x a b, realTwoForm (B x) a b =
      slide μ ((U ∩ D).indicator (fun z => realTwoForm (A z) a b)) k x) (x a : E) :
    formValue (B x) a = slide μ (localDiagonal U D A a) k x := by
  have hh := hB x a (Complex.I • a)
  rw [realTwoForm_j] at hh
  have he : (U ∩ D).indicator (fun z => realTwoForm (A z) a (Complex.I • a)) =
      fun z => 2 * localDiagonal U D A a z := by
    funext z
    by_cases hz : z ∈ U ∩ D
    · simp [hz, localDiagonal, realTwoForm_j]
    · simp [hz, localDiagonal]
  rw [he] at hh
  unfold slide at hh ⊢
  simp only [mul_assoc, integral_const_mul] at hh
  linarith

end KahlerExtension
