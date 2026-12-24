module

public import KahlerExtension.Foundations.Levi.LeviOperator
public import KahlerExtension.Foundations.Levi.LeviField
public import KahlerExtension.Foundations.Levi.LeviClosed
public import KahlerExtension.Foundations.Levi.SquareLower

/-!
# Closed fields for the energy estimate

The inequality (3.5) of Lemma 3.4(a) for smooth functions. Apply the
Levi operator to the square of the function. The bound is pointwise, so
Lemma 6.3 can use it for smooth approximations that are nonnegative with
nonnegative Levi form only on a compact set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {f : E → ℝ}

/-- For a real smooth f there is a smooth, closed operator field T on E whose quadratic form is
the Levi form of f². At each point where f ≥ 0, in each direction v with nonnegative Levi form of
f, the form T is nonnegative and (∂ᵥ f)² ≤ 2 `formValue (T z) v`. -/
theorem exists_square_field (hf : ContDiff ℝ ∞ f) :
    ∃ T : E → E →L[ℂ] E,
      ContDiff ℝ ∞ T ∧ IsClassicallyClosed univ T ∧
      (∀ z v, formValue (T z) v = leviValue (fun x => f x ^ 2) z v) ∧
      ∀ z, 0 ≤ f z → ∀ v, 0 ≤ leviValue f z v →
        0 ≤ formValue (T z) v ∧
        (fderiv ℝ f z v) ^ 2 ≤ 2 * formValue (T z) v := by
  have hf2 : ContDiff ℝ ∞ (fun x => f x ^ 2) := hf.pow 2
  obtain ⟨L, hL⟩ := exists_levi_operator E
  obtain ⟨hsmooth, hvalue, hform⟩ := levi_field L hL hf2
  let T : E → E →L[ℂ] E := fun z => L (fderiv ℝ (fderiv ℝ (fun x => f x ^ 2)) z)
  refine ⟨T, hsmooth, isClassicallyClosed_of_levi hf2 hform univ, hvalue, ?_⟩
  intro z hz v hv
  have hbound := sq_deriv_le_levi_square (f := f) (x := z) (hf.of_le (by simp)).contDiffAt hz v hv
  rw [← hvalue z v] at hbound
  constructor
  · nlinarith [sq_nonneg (fderiv ℝ f z v)]
  · exact hbound

end KahlerExtension
