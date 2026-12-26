module

public import OTConverse.Lines.Dense
public import OTConverse.Weights.Bounds
public import OTConverse.Weights.Removal

/-!
# Continuation of functions of finite weighted norm

If the point estimate holds and all holomorphic functions of finite
weighted norm continue, the weight extends across polar line defects.
For a bounded open subset of the plane the point estimate is automatic.
Neither result requires an envelope of holomorphy.
-/

public section

noncomputable section

open Set KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G : Set E} {φ : E → EReal}

/-- Extend one weight to a larger open set with polar line defects.
Density ensures that each omitted point can be reached by the discs
used to bound the weight. -/
theorem HasPointEstimate.extend_weight_of_continuation (he : HasPointEstimate D φ)
    (hD : IsOpen D) (hG : IsOpen G) (hs : D ⊆ G) (hd : G ⊆ closure D)
    (h : LineDefects D G) (hp : IsPSHOn φ D) (hext : ExtendsWeightedL2 D G φ) :
    ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ D :=
  h.extend_psh hD hG hs hp fun _ hx =>
    he.locally_bounded_of_continuation hD hG h hp hext hx (hd hx.1)

/-- On a nonempty bounded open subset of a convex planar domain, continuation
of the weighted Bergman space across polar defects extends the weight.
Connectedness and density of the smaller set follow from the defects. -/
theorem ExtendsWeightedL2.extend_weight_plane {U V : Set ℂ} {w : ℂ → EReal}
    (he : ExtendsWeightedL2 U V w) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hc : Convex ℝ V) (hs : U ⊆ V) (hne : U.Nonempty)
    (h : LineDefects U V) (hw : IsPSHOn w U) :
    ∃ ψ : ℂ → EReal, IsPSHOn ψ V ∧ EqOn ψ w U := by
  have hn := hne.mono (subset_inter hs Subset.rfl)
  obtain ⟨hcU, hd⟩ := h.connected_dense hU hV hc Subset.rfl hn
  rw [inter_eq_self_of_subset_right hs] at hcU hd
  have hpc := isPseudoconvex_of_finrank_one hU hb (Module.finrank_self ℂ)
  have hest : HasOTAt otConstant U w := isOTConstant_otConstant.hasOT ⟨hU, hcU, hb⟩ hpc w hw
  exact (hest.points (by simp)).extend_weight_of_continuation hU hV hs hd h hw he

end OTConverse
