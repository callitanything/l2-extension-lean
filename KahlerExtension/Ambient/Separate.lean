module

public import KahlerExtension.Ambient.Region

/-!
# Combining neighborhoods in the ambient construction

In Section 6.3 the metric and all weights may be handled on
different neighborhoods of the same point. Only the neighborhood for
the weights is required to be common to all weights.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] {μ : Measure E} {D N V : Set E} {A : E → E →L[ℂ] E} {p : E}

/-- Let `p` be an interior point of the closure of `D`. Suppose that the extension of the form by
zero is closed on a neighborhood `N` of `p`, and that every plurisubharmonic function on `D`
extends from `V ∩ D` to one neighborhood `V` of `p`. Then `p` lies in the ambient region. The set
`V` is common to all plurisubharmonic functions and may differ from `N`. -/
theorem IsClosedZeroExtension.mem_region (hm : IsClosedZeroExtension μ D N A)
    (hu : p ∈ interior (closure D)) (hn : N ∈ 𝓝 p) (hv : V ∈ 𝓝 p)
    (he : ∀ φ : E → EReal, IsPSHOn φ D →
      ∃ ψ : E → EReal, IsPSHOn ψ V ∧ EqOn ψ φ (V ∩ D)) :
    p ∈ ambientRegion μ D A := by
  let U : Set E := interior (N ∩ V ∩ interior (closure D))
  have hpU : p ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (inter_mem hn hv) (isOpen_interior.mem_nhds hu)
  have hsub : U ⊆ N ∩ V ∩ interior (closure D) := interior_subset
  have hpatch : IsAmbientPatch μ D A U := by
    refine ⟨isOpen_interior, fun z hz => (hsub hz).2, hm.mono (fun z hz => (hsub hz).1.1), ?_⟩
    intro φ hφ
    obtain ⟨ψ, hψ, heq⟩ := he φ hφ
    refine ⟨ψ, hψ.mono (fun z hz => (hsub hz).1.2), ?_⟩
    intro z hz
    exact heq ⟨(hsub hz.1).1.2, hz.2⟩
  exact hpatch.subset hpU

end KahlerExtension
