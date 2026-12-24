module

public import KahlerExtension.Extension.SectionTrace.MassLevi

/-!
# A directional transfer to the section test

Use the exchange of the two Levi directions in Lemma 7.1 and then
integrate by parts twice along the section.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v x : E} {g : E → ℝ}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {L : S →ₗᵢ[ℂ] E}
  {u : E → ℝ} {θ : S → ℝ}

/-- Suppose that on x + L(supp θ) the Levi form of u in the direction v equals that of g in the
direction L a. Then the Levi form at x of the translated mass of u in the direction v is the
integral of g on the section through x against the Levi form of θ in the direction a. -/
theorem translatedMass_exchange (a : S) (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g)
    (hx : ∀ z ∈ tsupport θ, leviValue u (x + L z) v = leviValue g (x + L z) (L a)) :
    leviValue (translatedMass ν L θ u) x v =
      ∫ z, g (x + L z) * leviValue θ z a ∂ν := by
  let q : S → ℝ := fun z => g (x + L z)
  have hq : ContDiff ℝ 2 q := by
    dsimp [q]
    exact hg.comp (contDiff_const.add (L.toContinuousLinearMap.restrictScalars ℝ).contDiff)
  have hlev (z : S) : leviValue q z a = leviValue g (x + L z) (L a) := by
    simpa [q] using leviValue_affine x L.toContinuousLinearMap z a hg.contDiffAt
  rw [translatedMass_levi L hθ hc hu x v]
  unfold translatedMass
  calc
    _ = ∫ z, θ z * leviValue q z a ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ tsupport θ
      · rw [hx z hz, hlev]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = _ := integral_levi_parts (μ := ν) hq hθ hc a

end KahlerExtension
