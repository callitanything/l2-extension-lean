module

public import KahlerExtension.Foundations.Plurisubharmonic.DiscMean
public import KahlerExtension.Foundations.Plurisubharmonic.PSH

/-!
# Disc witnesses for failure of the submean inequality

A real-valued continuous function can be tested with ordinary
integrals. The disc in Lemma 5.6 is necessarily nonconstant.
-/

public section

noncomputable section

open Set MeasureTheory Metric Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E}

/-- A continuous real function on `G` that satisfies the submean inequality on the boundary circle
of every closed disc `x + a w`, `‖a‖ ≤ 1`, contained in `G` is plurisubharmonic on `G`. -/
theorem isPSHOn_of_disc_mean {u : E → ℝ} (hu : ContinuousOn u G)
    (hm : ∀ x w : E, (∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ G) →
      u x ≤ ∫ a : Circle, u (x + (a : ℂ) • w) ∂circleLaw) :
    IsPSHOn (fun z => (u z : EReal)) G := by
  have hc : ContinuousOn (fun z => (u z : EReal)) G :=
    continuous_coe_real_ereal.continuousOn.comp hu (mapsTo_univ _ _)
  refine ⟨hc.upperSemicontinuousOn, ?_, ?_⟩
  · intro x hx
    exact EReal.coe_lt_top _
  · intro x v hd M hM
    have hnon (a : Circle) : 0 ≤ M - u (x + (a : ℂ) • v) := by
      apply sub_nonneg.mpr
      exact EReal.coe_le_coe_iff.mp (hM (a : ℂ) (by simp))
    have hcont : Continuous (fun a : Circle => u (x + (a : ℂ) • v)) := by
      have hco : ContinuousOn (fun a : ℂ => u (x + a • v)) (closedBall 0 1) := by
        apply hu.comp (by fun_prop)
        intro a ha
        exact hd a (by simpa [mem_closedBall, dist_zero_right] using ha)
      have hh : ContinuousOn (fun a : Circle => u (x + (a : ℂ) • v)) univ :=
        hco.comp continuous_subtypeVal.continuousOn (fun a _ => by simp [mem_closedBall, dist_zero_right])
      exact continuousOn_univ.mp hh
    have hiQ : Integrable (fun a : Circle => u (x + (a : ℂ) • v)) circleLaw :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi : Integrable (fun a : Circle => M - u (x + (a : ℂ) • v)) circleLaw :=
      (integrable_const M).sub hiQ
    have hin : (∫ a : Circle, M - u (x + (a : ℂ) • v) ∂circleLaw) ≤ M - u x := by
      have hs := integral_sub (integrable_const M) hiQ
      change (∫ a : Circle, M - u (x + (a : ℂ) • v) ∂circleLaw) =
        (∫ _ : Circle, M ∂circleLaw) - ∫ a : Circle, u (x + (a : ℂ) • v) ∂circleLaw at hs
      rw [hs]
      simp [Measure.real]
      linarith [hm x v hd]
    have he : (∫⁻ a : Circle, ENNReal.ofReal (M - u (x + (a : ℂ) • v)) ∂circleLaw) ≤
        ENNReal.ofReal (M - u x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnon)]
      exact ENNReal.ofReal_le_ofReal hin
    change (∫⁻ a : Circle, ((M : EReal) - ((u (x + (a : ℂ) • v) : ℝ) : EReal)).toENNReal ∂circleLaw) ≤
      ((M : EReal) - ((u x : ℝ) : EReal)).toENNReal
    have hval (r : ℝ) : ((M : EReal) - (r : EReal)).toENNReal = ENNReal.ofReal (M - r) :=
      EReal.real_coe_toENNReal (M - r)
    simpa only [hval] using he

/-- If a continuous real function `u` on `G` is not plurisubharmonic on `G`, then some closed disc
`x + a w`, `‖a‖ ≤ 1`, in `G` with `w ≠ 0` has a mean of `u` over its boundary circle strictly less
than `u x`. -/
theorem exists_bad_disc {u : E → ℝ} (hu : ContinuousOn u G)
    (h : ¬ IsPSHOn (fun z => (u z : EReal)) G) :
    ∃ x w : E, w ≠ 0 ∧ (∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ G) ∧
      (∫ a : Circle, u (x + (a : ℂ) • w) ∂circleLaw) < u x := by
  have hn : ¬ (∀ x w : E, (∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ G) →
      u x ≤ ∫ a : Circle, u (x + (a : ℂ) • w) ∂circleLaw) := by
    intro hm
    exact h (isPSHOn_of_disc_mean hu hm)
  push Not at hn
  obtain ⟨x, w, hd, hbad⟩ := hn
  refine ⟨x, w, ?_, hd, hbad⟩
  intro hw
  subst w
  simp [Measure.real] at hbad

end KahlerExtension
