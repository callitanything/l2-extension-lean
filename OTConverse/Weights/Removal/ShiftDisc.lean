module

public import KahlerExtension.Foundations.Plurisubharmonic.Local

/-! # Uniform neighborhoods of compact discs -/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension

namespace OTConverse

/-- A compact closed complex disc contained in an open set remains in that set when its center is
perturbed sufficiently little. -/
theorem eventually_shift_disc_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {x v : E}
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U) {xs : ℕ → E}
    (hxs : Tendsto xs atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∀ a : ℂ, ‖a‖ ≤ 1 → xs n + a • v ∈ U := by
  let K : Set E := (fun a : ℂ => x + a • v) '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro y ⟨a, ha, rfl⟩
    apply hd a
    simpa [mem_closedBall, dist_zero_right] using ha
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  filter_upwards [hxs.eventually (ball_mem_nhds x hδ)] with n hn a ha
  apply hδU
  apply mem_thickening_iff.mpr
  refine ⟨x + a • v, ⟨a, ?_, rfl⟩, ?_⟩
  · simpa [mem_closedBall, dist_zero_right] using ha
  · simpa [dist_add_right] using hn

end OTConverse
