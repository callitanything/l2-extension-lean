module

public import KahlerExtension.Contact.PlaneEstimates.SmoothMass

/-!
# Upper estimate supported on the transition set

For the smooth approximations in Lemma 6.3, positivity is required
only on the compact set controlling the transition term.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Set E} {T : E → E →L[ℂ] E}
  {θ w : E → ℝ} {a b : E} {s K : ℝ}

/-- A pointwise upper bound at every z. Let the Levi form of θ be at most K |·|², let w have
values in [0, s] on the support of θ, and let `F` contain the points of the support of dθ with w ≠
0. If T is nonnegative on `F`, then for an orthonormal pair (a, b) the quantity w
`planeLevi T a b θ` is at most 8 s K times the sum of `formValue T a` and `formValue T b` on `F`,
and at most 0 off `F`. -/
theorem transition_upper (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hθ : ∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2)
    (hw : ∀ z ∈ tsupport θ, w z ∈ Icc (0 : ℝ) s)
    (htrans : ∀ z ∈ tsupport (fderiv ℝ θ), w z ≠ 0 → z ∈ F)
    (hp : ∀ z ∈ F, ∀ v, 0 ≤ formValue (T z) v) (z : E) :
    w z * planeLevi (T z) a b θ z ≤
      (8 * s * K) * F.indicator (fun z => (formValue (T z) a + formValue (T z) b)) z := by
  by_cases hzF : z ∈ F
  · have htrace : 0 ≤ formValue (T z) a + formValue (T z) b :=
      add_nonneg (hp z hzF a) (hp z hzF b)
    rw [indicator_of_mem hzF]
    by_cases hzθ : z ∈ tsupport (fderiv ℝ θ)
    · have hwz := hw z (tsupport_fderiv_subset ℝ hzθ)
      have hup := planeLevi_upper (T z) a b (hp z hzF) ha hb hab (hθ z)
      have hnon : 0 ≤ 8 * K * (formValue (T z) a + formValue (T z) b) := by
        positivity
      calc
        _ ≤ w z * (8 * K * (formValue (T z) a + formValue (T z) b)) :=
          mul_le_mul_of_nonneg_left hup hwz.1
        _ ≤ s * (8 * K * (formValue (T z) a + formValue (T z) b)) :=
          mul_le_mul_of_nonneg_right hwz.2 hnon
        _ = _ := by ring
    · have hsecond : fderiv ℝ (fderiv ℝ θ) z = 0 := fderiv_of_notMem_tsupport ℝ hzθ
      have hL : planeLevi (T z) a b θ z = 0 := by
        simp [planeLevi, planeHessian, cyclicValue, hsecond]
      rw [hL, mul_zero]
      positivity
  · rw [indicator_of_notMem hzF, mul_zero]
    by_cases hzθ : z ∈ tsupport (fderiv ℝ θ)
    · have hw0 : w z = 0 := by
        by_contra hw0
        exact hzF (htrans z hzθ hw0)
      rw [hw0, zero_mul]
    · have hsecond : fderiv ℝ (fderiv ℝ θ) z = 0 := fderiv_of_notMem_tsupport ℝ hzθ
      have hL : planeLevi (T z) a b θ z = 0 := by
        simp [planeLevi, planeHessian, cyclicValue, hsecond]
      rw [hL, mul_zero]

end KahlerExtension
