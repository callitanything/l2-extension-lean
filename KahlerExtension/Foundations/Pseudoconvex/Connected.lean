module

public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Connected components of a pseudoconvex open set

For the hyperplane reduction in Lemma 2.3 the intermediate open sets
may have several components. Restrict an exhaustion to one component.
-/

public section

noncomputable section

open Set Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D U : Set E}

/-- An open subset `U` of a pseudoconvex set `D` that is relatively closed in `D` is
pseudoconvex. -/
theorem IsPseudoconvex.of_relatively_closed (h : IsPseudoconvex D)
    (hU : IsOpen U) (hsub : U ⊆ D) (hc : D ∩ closure U ⊆ U) :
    IsPseudoconvex U := by
  obtain ⟨_, u, hu, hpsh, hcompact⟩ := h
  refine ⟨hU, u, hu.mono hsub, hpsh.mono hsub, ?_⟩
  intro c
  have heq : {z ∈ U | u z ≤ c} = {z ∈ D | u z ≤ c} ∩ closure U := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨hsub hz.1, hz.2⟩, subset_closure hz.1⟩
    · intro hz
      exact ⟨hc ⟨hz.1.1, hz.2⟩, hz.1.2⟩
  rw [heq]
  exact (hcompact c).inter_right isClosed_closure

/-- The connected component of a point `x` in a pseudoconvex set `D` is pseudoconvex. For `x ∉ D`
it is the empty set by convention. -/
theorem IsPseudoconvex.component (h : IsPseudoconvex D) (x : E) :
    IsPseudoconvex (connectedComponentIn D x) := by
  by_cases hx : x ∈ D
  · apply h.of_relatively_closed h.isOpen.connectedComponentIn (connectedComponentIn_subset D x)
    intro y hy
    let x' : D := ⟨x, hx⟩
    have hclosed : IsClosed (connectedComponent x') := isClosed_connectedComponent
    obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.mp hclosed
    have hsub : connectedComponentIn D x ⊆ F := by
      rw [connectedComponentIn_eq_image hx]
      intro z hz
      obtain ⟨z, hz, rfl⟩ := hz
      have hz' : z ∈ (Subtype.val ⁻¹' F) := by rw [hFeq]; exact hz
      exact hz'
    have hyF : y ∈ F := closure_minimal hsub hF hy.2
    rw [connectedComponentIn_eq_image hx]
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    rw [← hFeq]
    exact hyF
  · have he : connectedComponentIn D x = ∅ := by
      simpa [connectedComponentIn_nonempty_iff, hx] using (not_nonempty_iff_eq_empty.mp (by simpa [connectedComponentIn_nonempty_iff] using hx))
    rw [he]
    exact isPseudoconvex_empty

end KahlerExtension
