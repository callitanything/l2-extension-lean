module

public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact

/-! # Submean inequalities from approximating plurisubharmonic minorants -/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {ψ : E → EReal}

/-- A bounded upper semicontinuous function inherits a disc submean inequality at a limit of
values of plurisubharmonic minorants. The centers of the approximating discs may vary. -/
theorem deficit_mean_of_minorant_sequence (hU : IsOpen U)
    (husc : UpperSemicontinuousOn ψ U) {M : ℝ} (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    {β : ℕ → E → EReal} (hβ : ∀ n, IsPSHOn (β n) U)
    (hbelow : ∀ n z, z ∈ U → β n z ≤ ψ z)
    {x v : E} (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U)
    {xs : ℕ → E} (hxs : Tendsto xs atTop (𝓝 x))
    (hdisc : ∀ᶠ n in atTop, ∀ a : ℂ, ‖a‖ ≤ 1 → xs n + a • v ∈ U)
    (hval : Tendsto (fun n => β n (xs n)) atTop (𝓝 (ψ x))) :
    (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ x := by
  let w := localDeficit U M ψ
  have hw : LowerSemicontinuous w := lowerSemicontinuous_localDeficit hU husc M
  have hpt (a : Circle) : w (x + (a : ℂ) • v) ≤
      liminf (fun n => w (xs n + (a : ℂ) • v)) atTop := by
    have ht : Tendsto (fun n => xs n + (a : ℂ) • v) atTop (𝓝 (x + (a : ℂ) • v)) :=
      hxs.add tendsto_const_nhds
    have hl := hw.le_liminf (x + (a : ℂ) • v)
    have hm := Filter.liminf_le_liminf_of_le ht (u := w) (by isBoundedDefault) (by isBoundedDefault)
    exact hl.trans hm
  have hmeas (n : ℕ) : AEMeasurable (fun a : Circle => w (xs n + (a : ℂ) • v)) circleLaw := by
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    exact (hw.measurable.comp (by fun_prop : Measurable (fun a : Circle => xs n + (a : ℂ) • v))).aemeasurable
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
  have hcent : Tendsto (fun n => deficit M (β n) (xs n)) atTop (𝓝 (deficit M ψ x)) := by
    exact hcont.continuousAt.tendsto.comp hval
  have hle : ∀ᶠ n in atTop,
      (∫⁻ a : Circle, w (xs n + (a : ℂ) • v) ∂circleLaw) ≤ deficit M (β n) (xs n) := by
    filter_upwards [hdisc] with n hn
    have hbound (a : ℂ) (ha : ‖a‖ ≤ 1) : β n (xs n + a • v) ≤ (M : EReal) :=
      (hbelow n _ (hn a ha)).trans (hM _ (hn a ha))
    have hmean := (hβ n).2.2 (xs n) v hn M hbound
    apply (lintegral_mono fun a => ?_).trans hmean
    have ha : xs n + (a : ℂ) • v ∈ U := hn a (by simp)
    simp only [w, localDeficit, indicator_of_mem ha, deficit]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hbelow n _ ha))
  calc
    (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) =
        ∫⁻ a : Circle, w (x + (a : ℂ) • v) ∂circleLaw := by
      apply lintegral_congr
      intro a
      simp [w, localDeficit, hd a (by simp)]
    _ ≤ ∫⁻ a : Circle, liminf (fun n => w (xs n + (a : ℂ) • v)) atTop ∂circleLaw :=
      lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ a : Circle, w (xs n + (a : ℂ) • v) ∂circleLaw) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ liminf (fun n => deficit M (β n) (xs n)) atTop :=
      Filter.liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
    _ = deficit M ψ x := hcent.liminf_eq

end OTConverse
