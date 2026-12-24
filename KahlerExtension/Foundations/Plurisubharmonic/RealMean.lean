module

public import KahlerExtension.Foundations.Plurisubharmonic.Shift
public import KahlerExtension.Foundations.Plurisubharmonic.Deficit

/-!
# The real mean inequality away from a null set of poles

Once the deficit is integrable, use the real-valued circular shift in
the mass estimate of Lemma 7.1. No value at a pole is used to infer
a pointwise real mean inequality.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Let `V` be a measurable function with values in `[0, ∞]`, finite at `x`, whose mean over the
circle with center `x` and radius vector `w` is at most `V x`. Then the same inequality holds for
the real-valued function `(V z).toReal`. -/
theorem circleShift_toReal_le {V : E → ℝ≥0∞} (hV : Measurable V) {x w : E}
    (hx : V x ≠ ∞)
    (hmean : (∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw) ≤ V x) :
    circleShift (fun z => (V z).toReal) w x ≤ (V x).toReal := by
  have hm : Measurable (fun a : Circle => V (x + (a : ℂ) • w)) := by
    apply hV.comp
    fun_prop
  have hfin : (∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw) ≠ ∞ :=
    ne_top_of_le_ne_top hx hmean
  have hae := ae_lt_top hm hfin
  unfold circleShift
  rw [integral_toReal hm.aemeasurable hae]
  exact ENNReal.toReal_mono hx hmean

/-- Let `ψ` be plurisubharmonic and at most `M` on `ball x (2 R)`, with deficit of finite integral
there. For each `w` with `‖w‖ < R`, at almost every point of `ball x R` the mean of the
real-valued deficit over the circle with radius vector `w` is at most its value at the center. The
exceptional null set may depend on `w`. -/
theorem IsPSHOn.ae_circleShift_le {x : E} {R M : ℝ} {ψ : E → EReal}
    (h : IsPSHOn ψ (ball x (2 * R))) (hM : ∀ z ∈ ball x (2 * R), ψ z ≤ M)
    (hint : (∫⁻ z, localDeficit (ball x (2 * R)) M ψ z ∂μ) < ∞)
    {w : E} (hw : ‖w‖ < R) :
    ∀ᵐ z ∂μ, z ∈ ball x R →
      circleShift (fun y => (localDeficit (ball x (2 * R)) M ψ y).toReal) w z ≤
        (localDeficit (ball x (2 * R)) M ψ z).toReal := by
  have hV := h.measurable_localDeficit isOpen_ball M
  have hae := ae_lt_top hV (ne_of_lt hint)
  filter_upwards [hae] with z hz hzball
  apply circleShift_toReal_le hV hz.ne
  apply h.localDeficit_mean hM z w
  intro a ha
  simp only [mem_ball] at hzball ⊢
  have ht := dist_triangle (z + a • w) z x
  have hnorm : dist (z + a • w) z ≤ ‖w‖ := by
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg w) ha
  linarith

end KahlerExtension
