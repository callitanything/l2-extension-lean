module

public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# Lower estimate on the set where the Levi bound holds

For a single plane test in Lemma 6.3, positivity is required
only on the chosen test support and on the overlap with the
fixed cutoff.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Set E} {T : E → E →L[ℂ] E}
  {θ w : E → ℝ} {a b : E} {c : ℝ}

/-- A pointwise lower bound at every z. For an orthonormal pair (a, b), the quantity θ
`planeLevi T a b w` is at least 8 c times the sum of `formValue T a` and `formValue T b` at the
points of `S` where the Levi form of w is at least c |·|², and is nonnegative elsewhere. Here θ ≥
0 equals 1 on `S`, and w has nonnegative Levi form on the support of θ. The form T need only be
nonnegative on `S` and on the common support of θ and w. -/
theorem good_lower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hθ : ∀ z, 0 ≤ θ z) (hone : ∀ z ∈ S, θ z = 1)
    (hw : ∀ z ∈ tsupport θ, ∀ v, 0 ≤ leviValue w z v)
    (hp : ∀ z ∈ S ∪ (tsupport θ ∩ tsupport w), ∀ v, 0 ≤ formValue (T z) v) (z : E) :
    (8 * c) * (S ∩ leviSuperlevel w c).indicator (fun z => (formValue (T z) a + formValue (T z) b)) z ≤
      θ z * planeLevi (T z) a b w z := by
  by_cases hz : z ∈ S ∩ leviSuperlevel w c
  · have hh := planeLevi_lower (T z) a b (hp z (Or.inl hz.1)) ha hb hab hz.2
    rw [indicator_of_mem hz, hone z hz.1, one_mul]
    nlinarith
  · rw [indicator_of_notMem hz, mul_zero]
    by_cases hθz : z ∈ tsupport θ
    · by_cases hwz : z ∈ tsupport w
      · have hP : 0 ≤ planeLevi (T z) a b w z := by
          apply planeHessian_nonneg (T z) a b _ (hp z (Or.inr ⟨hθz, hwz⟩))
          intro v
          have hh := hw z hθz v
          change 0 ≤ (fderiv ℝ (fderiv ℝ w) z v v +
            fderiv ℝ (fderiv ℝ w) z (Complex.I • v) (Complex.I • v)) / 4 at hh
          linarith
        exact mul_nonneg (hθ z) hP
      · rw [planeLevi_vanish a b hwz, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hθz, zero_mul]

end KahlerExtension
