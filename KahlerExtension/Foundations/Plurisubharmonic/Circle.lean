module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Normalized circular averages for the local potentials of Lemma 7.1

The measure is the multiplicative Haar measure assigning mass one to
the entire unit circle. In particular changes by a fixed phase preserve it.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory TopologicalSpace

namespace KahlerExtension

/-- The rotation-invariant probability measure on the unit circle, defined as the Haar measure
that gives mass one to the whole circle. -/
def circleLaw : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)

/-- The measure `circleLaw` is a probability measure. -/
@[instance] theorem circleLaw_probability : IsProbabilityMeasure circleLaw := by
  constructor
  simpa [circleLaw] using (Measure.haarMeasure_self (K₀ :=
    (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)))

/-- Multiplication by a fixed element of the unit circle preserves `circleLaw`. -/
theorem circleLaw_mul (a : Circle) :
    MeasurePreserving (fun z : Circle => a * z) circleLaw circleLaw := by
  unfold circleLaw
  exact measurePreserving_mul_left _ a

/-- The integral of a real function over the circle does not change when its argument is
multiplied by a fixed element of the unit circle. -/
theorem circleLaw_integral_mul (f : Circle → ℝ) (a : Circle) :
    (∫ z, f (a * z) ∂circleLaw) = ∫ z, f z ∂circleLaw := by
  unfold circleLaw
  exact integral_mul_left_eq_self f a

/-- The integral of a real function over the circle does not change when its argument is replaced
by its negative. -/
theorem circleLaw_integral_neg (f : Circle → ℝ) :
    (∫ z, f (-z) ∂circleLaw) = ∫ z, f z ∂circleLaw := by
  simpa using circleLaw_integral_mul f (-1 : Circle)

end KahlerExtension
