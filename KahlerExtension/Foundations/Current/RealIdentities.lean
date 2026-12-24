module

public import KahlerExtension.Foundations.Current.Closed

/-!
# Algebra of the real and complex directions

The passage to ambient forms in Lemma 6.2 uses only real
bilinearity, alternation and invariance under the complex structure.
The polarization formula also recovers all coefficients from diagonal
quadratic values.
-/

public section

noncomputable section

open Set Complex Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real two-form is additive in the first argument. -/
theorem realTwoForm_add_left (T : E →L[ℂ] E) (a b c : E) :
    realTwoForm T (a + b) c = realTwoForm T a c + realTwoForm T b c := by
  simp [realTwoForm, map_add, inner_add_left, inner_add_right]
  ring

/-- The real two-form is homogeneous for real scalars in the first argument. -/
theorem realTwoForm_smul_left (T : E →L[ℂ] E) (r : ℝ) (a b : E) :
    realTwoForm T (r • a) b = r * realTwoForm T a b := by
  simp [realTwoForm, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.mul_im]
  ring

/-- The real two-form is invariant under multiplication of both arguments by i. -/
theorem realTwoForm_jj (T : E →L[ℂ] E) (a b : E) :
    realTwoForm T (I • a) (I • b) = realTwoForm T a b := by
  simp [realTwoForm, map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]

/-- The real two-form is determined by the quadratic form q of the operator: its value on `a`, `b`
is (q(a - ib) - q(a + ib)) / 2. -/
theorem realTwoForm_polarization (T : E →L[ℂ] E) (a b : E) :
    realTwoForm T a b =
      (formValue T (a - I • b) - formValue T (a + I • b)) / 2 := by
  simp [realTwoForm, formValue, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.mul_re, Complex.mul_im]
  ring

/-- The parallelogram identity for the quadratic form of an operator, along the real line through
`a` in the direction `b`. -/
theorem formValue_parallelogram (T : E →L[ℂ] E) (a b : E) (s : ℝ) :
    formValue T (a + s • b) + formValue T (a - s • b) =
      2 * formValue T a + 2 * s ^ 2 * formValue T b := by
  simp [formValue, ← Complex.coe_smul, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.mul_re, Complex.mul_im]
  ring

end KahlerExtension
