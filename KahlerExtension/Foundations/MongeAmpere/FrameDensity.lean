module

public import KahlerExtension.Foundations.MongeAmpere.FrameSquare

/-!
# The determinant normalization for smooth potentials

Use the twice-wedge normalization of the two-plane contraction
for the smooth tests in Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {u : E → ℝ}

/-- For a smooth function u the density `planeMongeAmpere` on the frame `a`, `ia`, `b`, `ib` is the
algebraic expression `frameSquare` of the Levi operator of u. -/
theorem planeMongeAmpere_eq_frameSquare (hu : ContDiff ℝ ∞ u) (a b z : E) :
    planeMongeAmpere u a b z = frameSquare (smoothLeviField u z) a b := by
  have hf := (smoothLeviField_spec hu).2.2.2
  have hs : IsSymmSndFDerivAt ℝ u z :=
    ((hu.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  have h₁ := hs.eq a b
  have h₃ := hs.eq a (Complex.I • b)
  have h₄ := hs.eq b (Complex.I • a)
  have h₆ := hs.eq (Complex.I • a) (Complex.I • b)
  simp only [planeMongeAmpere, planeLevi, planeHessian, frameSquare, cyclicValue,
    ContinuousLinearMap.flip_apply, hf]
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg]
  simp only [h₁, h₃, h₄, h₆]
  ring

end KahlerExtension
