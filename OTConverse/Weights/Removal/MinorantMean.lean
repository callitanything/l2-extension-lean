module

public import OTConverse.Weights.Removal.CenterMean
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact

/-!
# Submean inequalities from approximating plurisubharmonic minorants

It suffices to approximate the value at the limiting center. On the boundaries of the
translated discs the pointwise inequality with the majorant already has the required
direction.
-/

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
  apply deficit_mean_of_convergent_bounds hU husc hd hxs hdisc hval
  filter_upwards [hdisc] with n hn
  have hbound (a : ℂ) (ha : ‖a‖ ≤ 1) : β n (xs n + a • v) ≤ (M : EReal) :=
    (hbelow n _ (hn a ha)).trans (hM _ (hn a ha))
  have hmean := (hβ n).2.2 (xs n) v hn M hbound
  apply (lintegral_mono fun a => ?_).trans hmean
  have ha : xs n + (a : ℂ) • v ∈ U := hn a (by simp)
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hbelow n _ ha))

end OTConverse
