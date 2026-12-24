module

public import KahlerExtension.Foundations.MongeAmpere.SmoothMA

/-!
# Symmetry of the smooth mixed density

The coefficient formula in Proposition 4.1 interchanges the two
smooth potentials, even on a degenerate frame.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {g u : E → ℝ}

/-- The mixed density of two smooth functions u and g in a frame a, b is symmetric in u and g.
The vectors a and b are arbitrary. -/
theorem smooth_mixed_symmetry (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g)
    (a b z : E) :
    planeLevi (smoothLeviField u z) a b g z =
      planeLevi (smoothLeviField g z) a b u z := by
  have hU := (smoothLeviField_spec hu).2.2.2 z
  have hG := (smoothLeviField_spec hg).2.2.2 z
  have hsu (v w : E) : fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fderiv ℝ u) z w v :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hsg (v w : E) : fderiv ℝ (fderiv ℝ g) z v w = fderiv ℝ (fderiv ℝ g) z w v :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  unfold planeLevi planeHessian cyclicValue
  simp only [ContinuousLinearMap.flip_apply, hU, hG]
  simp [smul_smul]
  rw [hsu b a, hsu (Complex.I • b) a, hsu (Complex.I • b) (Complex.I • a),
    hsu b (Complex.I • a), hsg b a, hsg (Complex.I • b) a,
    hsg (Complex.I • b) (Complex.I • a), hsg b (Complex.I • a)]
  ring

end KahlerExtension
