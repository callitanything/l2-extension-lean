module

public import KahlerExtension.OhsawaTakegoshi.RegularCase
public import KahlerExtension.Foundations.Pseudoconvex.RegularExhaustion
public import KahlerExtension.OhsawaTakegoshi.InnerEstimate

/-!
# From regular inner data to arbitrary weights

This establishes the reduction of Lemma 2.3 to the regular case,
retaining the same upper diameter bound in each inner estimate.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

universe u

/-- The hyperplane estimate in the regular case at diameter at most d implies the estimate on
connected bounded pseudoconvex domains for plurisubharmonic weights bounded below, with the same
d and C. -/
theorem HasRegularHyperplaneExtension.bounded_below {d : ℝ} {C : ℝ≥0}
    (h : HasRegularHyperplaneExtension.{u} d C) : HasBoundedBelowHyperplaneExtension.{u} d C := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD _ hb hd a L φ hφ hl
  obtain ⟨b, hlow⟩ := hl
  obtain ⟨V, hv, hcl, hm, he⟩ := hD.regular_exhaustion
  have hs (n) : V n ⊆ D := by rw [← he]; exact subset_iUnion V n
  have hsub (n) := (hcl n).trans (hs (n + 1))
  have hi := (sectionMap_isometry a L).continuous
  apply hasExtensionEstimate_of_inner hφ hD.isOpen hlow hi hv hm hsub he
  intro n f hf u hu hpos
  exact h hdim (V n) (hv n) ((Metric.diam_mono (hs n) hb).trans hd)
    a L u hu hpos (sectionMap a L ⁻¹' D) (hD.isOpen.preimage hi)
    (preimage_mono (hsub n)) f hf

/-- The hyperplane estimate in the regular case at diameter at most d implies the estimate for
all bounded pseudoconvex sets of diameter at most d and all plurisubharmonic weights, with the
same constant. -/
theorem HasRegularHyperplaneExtension.all_open {d : ℝ} {C : ℝ≥0}
    (h : HasRegularHyperplaneExtension.{u} d C) : HasHyperplaneExtension.{u} d C := by
  exact HasConnectedHyperplaneExtension.all_open (HasBoundedBelowHyperplaneExtension.all_weights
    (HasRegularHyperplaneExtension.bounded_below h))

end KahlerExtension
