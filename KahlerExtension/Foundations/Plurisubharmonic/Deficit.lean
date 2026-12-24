module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Localizing the deficit of a plurisubharmonic function

The restriction in Lemma 7.1 may have poles. On a bounded-above
neighborhood integrate its nonnegative deficit, first as an extended
quantity and then as an integrable real function.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ψ : E → EReal} {U : Set E} {M : ℝ}

/-- Localization by zero outside the domain, retaining infinite values. -/
def localDeficit (U : Set E) (M : ℝ) (ψ : E → EReal) := U.indicator (deficit M ψ)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- At a point of `U` where `ψ` is not `-∞`, the localized deficit is finite. -/
theorem localDeficit_finite {x : E} (hx : x ∈ U) (hf : ψ x ≠ ⊥) :
    localDeficit U M ψ x ≠ ∞ := by
  simp only [localDeficit, indicator_of_mem hx, deficit, EReal.toENNReal_ne_top_iff]
  cases h : ψ x <;> simp_all [← EReal.coe_sub]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- At a point of `U` where `ψ` has the real value `u ≤ M`, the localized deficit from `M` is
`M - u`. -/
theorem localDeficit_real {x : E} (hx : x ∈ U) {u : ℝ} (hf : ψ x = u) (hM : u ≤ M) :
    (localDeficit U M ψ x).toReal = M - u := by
  simp only [localDeficit, indicator_of_mem hx, deficit, hf, ← EReal.coe_sub,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hM)]

/-- Let `ψ` be plurisubharmonic on `U` and bounded above by `M` there. For every closed disc
`x + a v`, `‖a‖ ≤ 1`, contained in `U`, the mean of the localized deficit over the boundary circle
is at most its value at the center `x`. -/
theorem IsPSHOn.localDeficit_mean (h : IsPSHOn ψ U) (hM : ∀ x ∈ U, ψ x ≤ M)
    (x v : E) (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U) :
    (∫⁻ a : Circle, localDeficit U M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤
      localDeficit U M ψ x := by
  have hx : x ∈ U := by simpa using hd 0 (by simp)
  have he : ∀ a : Circle, localDeficit U M ψ (x + (a : ℂ) • v) =
      deficit M ψ (x + (a : ℂ) • v) := by
    intro a
    simp only [localDeficit, indicator_of_mem (hd a (by simp))]
  have hf : (fun a : Circle => localDeficit U M ψ (x + (a : ℂ) • v)) =
      (fun a : Circle => deficit M ψ (x + (a : ℂ) • v)) := funext he
  rw [hf]
  simp only [localDeficit, indicator_of_mem hx]
  exact h.2.2 x v hd M (fun a ha => hM _ (hd a ha))

variable [MeasurableSpace E] [BorelSpace E]

/-- The localized deficit of a plurisubharmonic function on an open set is Borel measurable on the
whole space. -/
theorem IsPSHOn.measurable_localDeficit (h : IsPSHOn ψ U) (hU : IsOpen U) (M : ℝ) :
    Measurable (localDeficit U M ψ) := by
  have hm : Measurable (fun z : U => ψ z) := by
    exact (upperSemicontinuous_restrict_iff.mpr h.1).measurable
  obtain ⟨g, hg, hg_eq⟩ := (MeasurableEmbedding.subtypeVal hU.measurableSet).exists_measurable_extend hm (fun _ => ⟨0⟩)
  have hdef : Measurable (deficit M g) := by
    unfold deficit
    exact measurable_ereal_toENNReal.comp (measurable_const.sub hg)
  have hind := hdef.indicator hU.measurableSet
  convert hind using 1
  ext x
  by_cases hx : x ∈ U
  · simp only [localDeficit, indicator_of_mem hx]
    have he : g x = ψ x := congrFun hg_eq ⟨x, hx⟩
    simp [deficit, he]
  · simp [localDeficit, hx]

end KahlerExtension
