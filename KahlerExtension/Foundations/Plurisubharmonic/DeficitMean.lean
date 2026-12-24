module

public import KahlerExtension.Foundations.Plurisubharmonic.RealMeanFinite

/-!
# Disc means for continuous functions

A real version of the submean inequality used in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {f : ℂ → ℝ} {x : ℂ} {M : ℝ}

/-- Let `f` be a continuous real function on `ℂ` that is at most `M` at `x` and on the circle
`x + a w`, `|a| = 1`. The supermean inequality for the deficit of `f` from `M` on this circle is
equivalent to the submean inequality `f x ≤ circleShift f w x`. -/
theorem deficit_mean_iff (hf : Continuous f) (w : ℂ) (hx : f x ≤ M)
    (hb : ∀ a : Circle, f (x + (a : ℂ) * w) ≤ M) :
    ((∫⁻ a : Circle, deficit M (fun z => (f z : EReal)) (x + (a : ℂ) * w)
      ∂circleLaw) ≤ deficit M (fun z => (f z : EReal)) x) ↔ f x ≤ circleShift f w x := by
  have hcont : Continuous (fun a : Circle => f (x + (a : ℂ) * w)) := by
    apply hf.comp
    fun_prop
  have hi : Integrable (fun a : Circle => f (x + (a : ℂ) * w)) circleLaw :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Integrable (fun a : Circle => M - f (x + (a : ℂ) * w)) circleLaw :=
    (integrable_const M).sub hi
  have hnon : ∀ᵐ a : Circle ∂circleLaw, 0 ≤ M - f (x + (a : ℂ) * w) :=
    Filter.Eventually.of_forall (fun a => sub_nonneg.mpr (hb a))
  have heq : (∫⁻ a : Circle, deficit M (fun z => (f z : EReal)) (x + (a : ℂ) * w) ∂circleLaw) =
      ENNReal.ofReal (M - circleShift f w x) := by
    have hdval : (fun a : Circle => deficit M (fun z => (f z : EReal)) (x + (a : ℂ) * w)) =
        (fun a : Circle => ENNReal.ofReal (M - f (x + (a : ℂ) * w))) := by
      funext a
      simp [deficit, ← EReal.coe_sub]
    rw [hdval, ← ofReal_integral_eq_lintegral_ofReal hd hnon]
    congr 1
    rw [integral_sub (integrable_const M) hi]
    simp [circleShift, smul_eq_mul]
  rw [heq]
  simp only [deficit, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hx)]
  constructor <;> intro h <;> linarith

end KahlerExtension
