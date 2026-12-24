module

public import KahlerExtension.Foundations.Levi.LeviOperator
public import KahlerExtension.Foundations.Levi.LeviField
public import KahlerExtension.Foundations.Levi.LeviClosed
public import KahlerExtension.Foundations.Plane.Square

/-!
# The smooth Monge–Ampère density

The normalization in Proposition 4.1 uses the same contraction as
the plane Stokes formula in Lemma 6.1.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {u : E → ℝ}

/-- The operator associated to the real Hessian of a potential. -/
def smoothLeviField (u : E → ℝ) (z : E) : E →L[ℂ] E :=
  (exists_levi_operator E).choose (fderiv ℝ (fderiv ℝ u) z)

/-- The contraction of the Levi form with itself on the frame a, ia, b, ib. -/
def planeMongeAmpere (u : E → ℝ) (a b : E) (z : E) : ℝ :=
  planeLevi (smoothLeviField u z) a b u z

/-- For a smooth function u the operator field `smoothLeviField u` is smooth and closed on the whole
space. Its quadratic form is the Levi form of u, and its real two-form is given by the stated
combination of second derivatives. -/
theorem smoothLeviField_spec (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (smoothLeviField u) ∧ IsClassicallyClosed univ (smoothLeviField u) ∧
      (∀ z v, formValue (smoothLeviField u z) v = leviValue u z v) ∧
      (∀ z v w, realTwoForm (smoothLeviField u z) v w =
        (fderiv ℝ (fderiv ℝ u) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ u) z v (Complex.I • w)) / 2) := by
  obtain ⟨hs, hv, hform⟩ := levi_field _ (exists_levi_operator E).choose_spec hu
  exact ⟨hs, isClassicallyClosed_of_levi hu hform univ, hv, hform⟩

end KahlerExtension
