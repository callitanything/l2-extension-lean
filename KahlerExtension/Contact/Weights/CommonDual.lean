module

public import KahlerExtension.Contact.Weights.AmbientDual
public import KahlerExtension.Contact.Weights.OpenDirections
public import KahlerExtension.Contact.PlaneEstimates.CommonPlane

/-!
# All directions on the smaller ball

Use the open set of pairs chosen in Lemma 6.1. The directional
estimate in Lemma 6.3 is needed on a single ball for every weight,
although its constant can depend on the weight and direction.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N U : Set E} {u : E → ℝ} {v : E}

/-- If the tests of Lemma 6.1 are available for an open family of two-planes on a bounded set `N`,
then every nonnegative plurisubharmonic function on the open set `U ⊇ D` has the estimate
`HasDualBound` on `N ∩ D` in every direction. The constant may depend on the function and the
direction. -/
theorem HasCommonPlaneTests.dual_bounds (ht : HasCommonPlaneTests D N U)
    (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z) (hD : D ⊆ U) (hN : Bornology.IsBounded N) :
    ∀ v : E, HasDualBound (N ∩ D) u v := by
  obtain ⟨F, c, s, B, hF, hFU, hc, hs, hB, W, hW, hne, hplanes⟩ := ht
  apply hasDualBound_of_open_pairs hW hne
  intro f hf
  obtain ⟨P, hd, hf1, _, hp⟩ := hplanes f hf
  apply hasDualBound_of_plane P hd hU hu h0 hD hN hF hFU hc hs hB _ hf1
  filter_upwards [hp] with y hy
  exact hy.1

end KahlerExtension
