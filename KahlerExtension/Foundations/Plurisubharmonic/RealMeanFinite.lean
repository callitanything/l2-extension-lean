module

public import KahlerExtension.Foundations.Plurisubharmonic.RealMean

/-!
# From bounded plurisubharmonic functions to real inequalities

For Lemma 6.1 and the energy estimates, truncate the function
from below before taking a real convolution. On an open set with
a finite upper bound the deficit circle inequality can be subtracted
from the integral of the constant upper bound.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {M : ℝ}

/-- Let `u` be a real plurisubharmonic function on an open set `U`, bounded above by `M` there. If
the closed disc `x + a w`, `‖a‖ ≤ 1`, lies in `U`, then `u x` is at most the mean
`circleShift u w x` over its boundary circle. -/
theorem real_circle_le (hU : IsOpen U) (h : IsPSHOn (fun z => (u z : EReal)) U)
    (hM : ∀ z ∈ U, u z ≤ M)
    {x w : E} (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ U) :
    u x ≤ circleShift u w x := by
  have hx : x ∈ U := by simpa using hd 0 (by simp)
  have hbound : ∀ z ∈ U, (u z : EReal) ≤ (M : EReal) := by
    intro z hz
    exact_mod_cast hM z hz
  let V := localDeficit U M (fun z => (u z : EReal))
  have hV : Measurable V := h.measurable_localDeficit hU M
  have hfin : V x ≠ ∞ := localDeficit_finite hx (by simp)
  have hmean : (∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw) ≤ V x :=
    h.localDeficit_mean hbound x w hd
  have hreal := circleShift_toReal_le hV hfin hmean
  have hmeas : AEMeasurable (fun a : Circle => V (x + (a : ℂ) • w)) circleLaw := by
    apply (hV.comp ?_).aemeasurable
    fun_prop
  have hint : Integrable (fun a : Circle => (V (x + (a : ℂ) • w)).toReal) circleLaw :=
    integrable_toReal_of_lintegral_ne_top hmeas (ne_top_of_le_ne_top hfin hmean)
  have heq (a : Circle) : (V (x + (a : ℂ) • w)).toReal = M - u (x + (a : ℂ) • w) := by
    apply localDeficit_real (hd a (by simp)) rfl
    exact hM _ (hd a (by simp))
  have hval : (V x).toReal = M - u x := localDeficit_real hx rfl (hM x hx)
  have hu : Integrable (fun a : Circle => u (x + (a : ℂ) • w)) circleLaw := by
    have hi' : Integrable (fun a : Circle => M - u (x + (a : ℂ) • w)) circleLaw := by
      convert hint using 1
      funext a
      exact (heq a).symm
    convert (integrable_const M).sub hi' using 1
    ext a
    simp
  unfold circleShift at hreal ⊢
  simp_rw [heq] at hreal
  rw [hval, integral_sub (integrable_const M) hu] at hreal
  simp only [integral_const] at hreal
  simp at hreal
  linarith

end KahlerExtension
