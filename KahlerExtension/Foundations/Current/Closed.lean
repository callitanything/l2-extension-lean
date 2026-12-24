module

public import KahlerExtension.Foundations.Current.Form
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The real two-form and the extension by zero

For Definition 5.1(1) use the scalar test for the exterior derivative
on three constant real vectors. Both conditions are tested on open
neighborhoods. Integrals against the zero extension can be written
over the original set.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U G : Set E} {A : E → E →L[ℂ] E}

/-- The real alternating form associated with the Hermitian part of T. -/
def realTwoForm (T : E →L[ℂ] E) (v w : E) : ℝ :=
  (inner ℂ v (T w)).im - (inner ℂ w (T v)).im

omit [MeasurableSpace E] in
/-- The real two-form on the pair `v`, `iv` is twice the quadratic form at `v`. -/
theorem realTwoForm_j (T : E →L[ℂ] E) (v : E) :
    realTwoForm T v (Complex.I • v) = 2 * formValue T v := by
  simp [realTwoForm, formValue, map_smul, inner_smul_right, inner_smul_left,
    Complex.mul_im]
  ring

omit [MeasurableSpace E] in
/-- The real two-form is alternating: exchanging the two vectors changes the sign. -/
theorem realTwoForm_swap (T : E →L[ℂ] E) (v w : E) :
    realTwoForm T w v = -realTwoForm T v w := by
  unfold realTwoForm
  ring

/-- Local integrability of the coefficients in constant directions. -/
def HasLocalCoefficients (μ : Measure E) (D U : Set E) (A : E → E →L[ℂ] E) : Prop :=
  ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧
    ∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (V ∩ D) μ

/-- The pairing with a differentiated scalar test, up to a common sign. -/
def exteriorTest (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) (f : E → ℝ) (v w t : E) : ℝ :=
  ∫ z in D, (fderiv ℝ f z v * realTwoForm (A z) w t +
    fderiv ℝ f z w * realTwoForm (A z) t v +
    fderiv ℝ f z t * realTwoForm (A z) v w) ∂μ

/-- The integral over a measurable set of a nonnegative function times a
nonnegative form is nonnegative. No regularity of the function is needed. -/
theorem setIntegral_formValue_nonneg (hD : MeasurableSet D)
    (h : ∀ x ∈ D, ∀ v : E, 0 ≤ formValue (A x) v) {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (v : E) :
    0 ≤ ∫ z in D, g z * formValue (A z) v ∂μ :=
  setIntegral_nonneg hD fun x hx => mul_nonneg (hg x) (h x hx v)

/-- Local distributional closedness of the extension of the real form by zero. -/
def IsClosedZeroExtension (μ : Measure E) (D U : Set E) (A : E → E →L[ℂ] E) : Prop :=
  HasLocalCoefficients μ D U A ∧
  ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧
    ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
      ∀ v w t, exteriorTest μ D A f v w t = 0

/-- If the extension by zero is closed on `G`, then it is closed on every subset of `G`. -/
theorem IsClosedZeroExtension.mono (h : IsClosedZeroExtension μ D G A) (hs : U ⊆ G) :
    IsClosedZeroExtension μ D U A := by
  refine ⟨fun x hx => h.1 x (hs hx), ?_⟩
  intro x hx
  exact h.2 x (hs hx)

end KahlerExtension
