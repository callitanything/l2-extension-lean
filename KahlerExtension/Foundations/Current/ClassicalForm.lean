module

public import KahlerExtension.Foundations.Current.Closed
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closedness of a classical form in constant directions

The local form on D in Definition 5.1 is smooth. One continuous
derivative of each real coefficient suffices to test closedness.
Only the Hermitian part of the operator field enters the form.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E}
  {A : E → E →L[ℂ] E}

/-- The exterior derivative vanishes on each constant triple. -/
def IsClassicallyClosed (D : Set E) (A : E → E →L[ℂ] E) : Prop :=
  ∀ x ∈ D, ∀ v w t : E,
    fderiv ℝ (fun z => realTwoForm (A z) w t) x v +
    fderiv ℝ (fun z => realTwoForm (A z) t v) x w +
    fderiv ℝ (fun z => realTwoForm (A z) v w) x t = 0

/-- If `A` is continuously differentiable on `D`, then so is the coefficient of its real two-form on
two fixed vectors. -/
theorem realTwoForm_contDiffOn (hA : ContDiffOn ℝ 1 A D) (v w : E) :
    ContDiffOn ℝ 1 (fun z => realTwoForm (A z) v w) D := by
  have hreal : ContDiffOn ℝ 1 (fun z => (A z).restrictScalars ℝ) D := by
    exact (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.comp_contDiffOn hA
  have hw : ContDiffOn ℝ 1 (fun z => A z w) D := by
    exact hreal.clm_apply contDiffOn_const
  have hv : ContDiffOn ℝ 1 (fun z => A z v) D := by
    exact hreal.clm_apply contDiffOn_const
  have h1 : ContDiffOn ℝ 1 (fun z => (inner ℂ v (A z w)).im) D := by
    exact Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_const.inner ℂ hw)
  have h2 : ContDiffOn ℝ 1 (fun z => (inner ℂ w (A z v)).im) D := by
    exact Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_const.inner ℂ hv)
  exact h1.sub h2

/-- A form with constant coefficients is closed on every set. -/
theorem isClassicallyClosed_const (D : Set E) (T : E →L[ℂ] E) :
    IsClassicallyClosed D (fun _ => T) := by
  intro x hx v w t
  simp

end KahlerExtension
