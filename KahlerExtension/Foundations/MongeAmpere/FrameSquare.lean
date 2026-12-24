module

public import KahlerExtension.Foundations.MongeAmpere.SmoothMA

/-!
# The squared form on a complex two-frame

In the smooth comparison in Lemma 2.2 the contraction with
the same Hessian equals twice the top exterior power.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The plane density of a two-form wedged with itself, times two. -/
def frameSquare (T : E →L[ℂ] E) (a b : E) : ℝ :=
  4 * (realTwoForm T a (Complex.I • a) * realTwoForm T b (Complex.I • b) -
    realTwoForm T a b ^ 2 - realTwoForm T a (Complex.I • b) ^ 2)

/-- The expression `frameSquare` is at most 16 times the product of the two diagonal values of the
quadratic form. No sign of the form is assumed. -/
theorem frameSquare_le (T : E →L[ℂ] E) (a b : E) :
    frameSquare T a b ≤ 16 * formValue T a * formValue T b := by
  rw [frameSquare, realTwoForm_j, realTwoForm_j]
  nlinarith [sq_nonneg (realTwoForm T a b), sq_nonneg (realTwoForm T a (Complex.I • b))]

end KahlerExtension
