module

public import KahlerExtension.Localization.PolarLevels

/-!
# The localization input on all complex two-planes

Apply Proposition 4.1 to the strict smooth case in Lemma 6.1.
The two classical inputs have no dependence on the metric,
the missing set or the separating plurisubharmonic function.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two smooth test statements from Lemma 2.2 on each complex
two-plane. Both measures use the same ordered frame on a ball. -/
def HasPlaneCapacity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
    ∀ p : P, ∀ r : ℝ, 0 < r → ∃ a b : P,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℂ = 0 ∧
      DetectsNonpolarCompacts (complexVolume ↥P) a b p r ∧
      HasSmoothExtremals (complexVolume ↥P) a b p r

/-- The capacity properties of Lemma 2.2 on all complex two-planes imply the localization
property of `HasCutoffLocalization` on E. -/
theorem HasPlaneCapacity.localization (h : HasPlaneCapacity E) :
    HasCutoffLocalization E := by
  intro P hP D U T hD _ _ hT _ hc hcut p r hr _ q hq hpos hb
  obtain ⟨a, b, ha, hbn, hab, hdet, hext⟩ := h P hP p r hr
  obtain ⟨c, hc0, hl⟩ := hpos
  apply polar_of_smooth_capacity hdet hext ha hbn hab hD (hT.of_le (by simp)) hc hcut hr
    _ _ _ hb
  · intro z hz
    exact (hq z hz).self_of_nhds.continuousAt.continuousWithinAt
  · intro z hz
    exact (hq z (ball_subset_closedBall hz)).self_of_nhds.of_le (by simp)
  · intro z hz v
    exact (mul_nonneg hc0.le (sq_nonneg _)).trans (hl z (ball_subset_closedBall hz) v)

end KahlerExtension
