module

public import KahlerExtension.Foundations.Plurisubharmonic.Deficit
public import KahlerExtension.Foundations.Plurisubharmonic.RotatedBall

/-!
# A local integral bound at reached points

In Lemma 7.1 the center x can be a pole of the restricted potential.
Choose a nearby finite point y. Average around y to bound the integral
on a smaller ball around x.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {ψ : E → EReal} {x y : E} {R M : ℝ}

/-- Let `ψ` be plurisubharmonic and at most `M` on `ball x (4 R)`, and let `y ∈ ball x R`. The
integral of the deficit of `ψ` from `M` over `ball x (2 R)` is at most the deficit at `y` times
the measure of a ball of radius `3 R`. -/
theorem IsPSHOn.integral_deficit_bound (h : IsPSHOn ψ (ball x (4 * R)))
    (hM : ∀ z ∈ ball x (4 * R), ψ z ≤ M) (hy : y ∈ ball x R) :
    (∫⁻ z, localDeficit (ball x (2 * R)) M ψ z ∂μ) ≤
      deficit M ψ y * μ (ball (0 : E) (3 * R)) := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hy
  have hy4 : y ∈ ball x (4 * R) := by
    simp only [mem_ball] at hy ⊢
    linarith
  have hsub : ball x (2 * R) ⊆ ball y (3 * R) := by
    intro z hz
    simp only [mem_ball] at hz hy ⊢
    have ht := dist_triangle z x y
    rw [dist_comm x y] at ht
    linarith
  have hsub4 : ball x (2 * R) ⊆ ball x (4 * R) := by
    intro z hz
    simp only [mem_ball] at hz ⊢
    linarith
  have hmean : ∀ w ∈ ball (0 : E) (3 * R),
      (∫⁻ a : Circle, localDeficit (ball x (4 * R)) M ψ (y + (a : ℂ) • w) ∂circleLaw) ≤
        localDeficit (ball x (4 * R)) M ψ y := by
    intro w hw
    apply h.localDeficit_mean hM y w
    intro a ha
    simp only [mem_ball, dist_eq_norm, sub_zero] at hw
    simp only [mem_ball]
    have ht := dist_triangle (y + a • w) y x
    have hh : dist (y + a • w) y ≤ ‖w‖ := by
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg w) ha
    simp only [mem_ball] at hy
    linarith
  have hbound := lintegral_ball_le_of_circle (μ := μ)
    (h.measurable_localDeficit isOpen_ball M) hmean
  have hyval : localDeficit (ball x (4 * R)) M ψ y = deficit M ψ y := by
    simp [localDeficit, hy4]
  rw [hyval] at hbound
  calc
    _ = ∫⁻ z in ball x (2 * R), deficit M ψ z ∂μ := by
      exact lintegral_indicator measurableSet_ball _
    _ ≤ ∫⁻ z in ball y (3 * R), localDeficit (ball x (4 * R)) M ψ z ∂μ := by
      calc
        _ = ∫⁻ z in ball x (2 * R), localDeficit (ball x (4 * R)) M ψ z ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          simp [localDeficit, hsub4 hz]
        _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := hbound

/-- Let `ψ` be plurisubharmonic and at most `M` on `ball x (4 R)`. If `ψ` is not `-∞` at some
point of `ball x R`, then the integral of its deficit over `ball x (2 R)` is finite. -/
theorem IsPSHOn.lintegral_deficit_lt_top (h : IsPSHOn ψ (ball x (4 * R)))
    (hM : ∀ z ∈ ball x (4 * R), ψ z ≤ M)
    (hy : y ∈ ball x R) (hf : ψ y ≠ ⊥) :
    (∫⁻ z, localDeficit (ball x (2 * R)) M ψ z ∂μ) < ∞ := by
  have hy4 : y ∈ ball x (4 * R) := by
    have hR : 0 < R := lt_of_le_of_lt dist_nonneg hy
    simp only [mem_ball] at hy ⊢
    linarith
  have hfin : deficit M ψ y ≠ ∞ := by
    simpa [localDeficit, hy4] using (localDeficit_finite (U := ball x (4 * R)) (M := M) hy4 hf)
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hball : μ (ball (0 : E) (3 * R)) ≠ ∞ :=
    ne_of_lt (measure_ball_lt_top (μ := μ))
  exact lt_of_le_of_lt (h.integral_deficit_bound hM hy) (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (lt_top_iff_ne_top.mpr hball))

/-- Let `ψ` be plurisubharmonic and at most `M` on `ball x (4 R)`, and not `-∞` at some point of
`ball x R`. The real-valued deficit of `ψ` on `ball x (2 R)`, extended by zero, is integrable. At
a pole its value is `0` by the convention for `ENNReal.toReal`. -/
theorem IsPSHOn.integrable_deficit (h : IsPSHOn ψ (ball x (4 * R)))
    (hM : ∀ z ∈ ball x (4 * R), ψ z ≤ M)
    (hy : y ∈ ball x R) (hf : ψ y ≠ ⊥) :
    Integrable (fun z => (localDeficit (ball x (2 * R)) M ψ z).toReal) μ := by
  apply integrable_toReal_of_lintegral_ne_top
  · have hR : 0 < R := lt_of_le_of_lt dist_nonneg hy
    have hsub : ball x (2 * R) ⊆ ball x (4 * R) := by
      intro z hz
      simp only [mem_ball] at hz ⊢
      linarith
    exact ((h.mono hsub).measurable_localDeficit isOpen_ball M).aemeasurable
  · exact ne_of_lt (h.lintegral_deficit_lt_top hM hy hf)

end KahlerExtension
