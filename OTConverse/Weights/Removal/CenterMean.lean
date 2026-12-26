module

public import KahlerExtension.Foundations.Plurisubharmonic.Local

/-!
# Passing circular inequalities to limiting centers

Lower semicontinuity of the circular mean of the deficit lets the centers vary. The values
on the right may be those of the weight itself or those of an approximating sequence of
minorants.
-/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {ψ : E → EReal}

/-- The circular mean of a lower semicontinuous nonnegative extended-real function is lower
semicontinuous in its center. -/
theorem lowerSemicontinuous_centerMean {w : E → ℝ≥0∞} (hw : LowerSemicontinuous w) (v : E) :
    LowerSemicontinuous (fun x => ∫⁻ a : Circle, w (x + (a : ℂ) • v) ∂circleLaw) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro x
  calc
    _ ≤ ∫⁻ a : Circle, liminf (fun y : E => w (y + (a : ℂ) • v)) (𝓝 x) ∂circleLaw := by
      apply lintegral_mono
      intro a
      exact (hw.comp (continuous_id.add continuous_const)).le_liminf x
    _ ≤ _ := lintegral_liminf_le' (fun y =>
      (hw.measurable.comp (by fun_prop : Measurable (fun a : Circle => y + (a : ℂ) • v))).aemeasurable)

/-- Pass circular bounds to a limit of centers. The value used on the right
may come from the function itself or from an approximating minorant. Only
convergence to the value at the limiting center is needed. -/
theorem deficit_mean_of_convergent_bounds (hU : IsOpen U) (husc : UpperSemicontinuousOn ψ U)
    {M : ℝ} {x v : E} (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U)
    {xs : ℕ → E} (hxs : Tendsto xs atTop (𝓝 x))
    (hdisc : ∀ᶠ n in atTop, ∀ a : ℂ, ‖a‖ ≤ 1 → xs n + a • v ∈ U)
    {c : ℕ → EReal} (hval : Tendsto c atTop (𝓝 (ψ x)))
    (hmean : ∀ᶠ n in atTop, (∫⁻ a : Circle, deficit M ψ (xs n + (a : ℂ) • v) ∂circleLaw) ≤
      ((M : EReal) - c n).toENNReal) :
    (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ x := by
  let w := localDeficit U M ψ
  have hw : LowerSemicontinuous w := lowerSemicontinuous_localDeficit hU husc M
  have hm := lowerSemicontinuous_centerMean hw v
  have hl := hm.le_liminf x
  have hmap := Filter.liminf_le_liminf_of_le hxs
    (u := fun y => ∫⁻ a : Circle, w (y + (a : ℂ) • v) ∂circleLaw)
    (by isBoundedDefault) (by isBoundedDefault)
  have hcont : Continuous (fun t : EReal => ((M : EReal) - t).toENNReal) := by
    apply EReal.continuous_toENNReal.comp
    apply continuous_iff_continuousAt.mpr
    intro t
    have ha := EReal.continuousAt_add (p := ((M : EReal), -t))
      (Or.inl (EReal.coe_ne_top M)) (Or.inl (EReal.coe_ne_bot M))
    have hp : ContinuousAt (fun s : EReal => ((M : EReal), -s)) t :=
      continuousAt_const.prodMk continuous_neg.continuousAt
    change ContinuousAt (fun s : EReal => (M : EReal) + -s) t
    exact ContinuousAt.comp (f := fun s : EReal => ((M : EReal), -s)) (x := t) ha hp
  have hcent : Tendsto (fun n => ((M : EReal) - c n).toENNReal) atTop (𝓝 (deficit M ψ x)) :=
    hcont.continuousAt.tendsto.comp hval
  have hevent : ∀ᶠ n in atTop, (∫⁻ a : Circle, w (xs n + (a : ℂ) • v) ∂circleLaw) ≤
      ((M : EReal) - c n).toENNReal := by
    filter_upwards [hdisc, hmean] with n hn hm'
    have heq : (fun a : Circle => w (xs n + (a : ℂ) • v)) =
        (fun a : Circle => deficit M ψ (xs n + (a : ℂ) • v)) := by
      funext a
      simp [w, localDeficit, hn a (by simp)]
    rwa [heq]
  have hcompare := Filter.liminf_le_liminf hevent (by isBoundedDefault) (by isBoundedDefault)
  have heq : (fun a : Circle => w (x + (a : ℂ) • v)) =
      (fun a : Circle => deficit M ψ (x + (a : ℂ) • v)) := by
    funext a
    simp [w, localDeficit, hd a (by simp)]
  rw [← heq]
  exact hl.trans (hmap.trans (hcompare.trans_eq hcent.liminf_eq))

/-- A submean inequality passes to a limit of centers when the upper semicontinuous weight values
also converge at those centers. -/
theorem deficit_mean_of_center_limit (hU : IsOpen U) (husc : UpperSemicontinuousOn ψ U)
    {M : ℝ} {x v : E} (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U)
    {xs : ℕ → E} (hxs : Tendsto xs atTop (𝓝 x))
    (hdisc : ∀ᶠ n in atTop, ∀ a : ℂ, ‖a‖ ≤ 1 → xs n + a • v ∈ U)
    (hval : Tendsto (fun n => ψ (xs n)) atTop (𝓝 (ψ x)))
    (hmean : ∀ᶠ n in atTop, (∫⁻ a : Circle, deficit M ψ (xs n + (a : ℂ) • v) ∂circleLaw) ≤
      deficit M ψ (xs n)) :
    (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ x := by
  exact deficit_mean_of_convergent_bounds hU husc hd hxs hdisc hval hmean

end OTConverse
