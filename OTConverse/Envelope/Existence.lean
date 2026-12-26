module

public import OTConverse.Envelope.Propagation
public import OTConverse.Envelope.Universal

/-!
# Construction of the schlicht envelope

For Theorem 3.4 take the union of all open sets in the closure on which
every holomorphic function extends in agreement with the entire overlap.
Density gives gluing. The propagation lemma rules out any further
simultaneous continuation from an open patch, implying pseudoconvexity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D G : Set E}

/-- The union of open sets in the closure admitting simultaneous holomorphic
extension in agreement with the entire overlap. -/
def extensionRegion (D : Set E) : Set E :=
  {x | ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ closure D ∧ ContinuesFrom D (V ∩ D) V}

/-- The extension region is open. -/
theorem isOpen_extensionRegion (D : Set E) : IsOpen (extensionRegion D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨V, hV, hx, hs, he⟩
  exact mem_of_superset (hV.mem_nhds hx) fun y hy => ⟨V, hV, hy, hs, he⟩

/-- The original open set lies in its extension region. -/
theorem subset_extensionRegion (hD : IsOpen D) : D ⊆ extensionRegion D := by
  intro x hx
  exact ⟨D, hD, hx, subset_closure, fun f hf => ⟨f, hf, fun _ _ => rfl⟩⟩

/-- The extension region lies in the closure of the original set. -/
theorem extensionRegion_subset_closure (D : Set E) : extensionRegion D ⊆ closure D := by
  rintro x ⟨V, _, hx, hs, _⟩
  exact hs hx

/-- All holomorphic functions extend to the entire extension region. -/
theorem extendsHolomorphic_extensionRegion (hD : IsOpen D) :
    ExtendsHolomorphic D (extensionRegion D) := by
  intro f hf
  have hG := isOpen_extensionRegion D
  have hopen : IsOpen (extensionRegion D ∩ closure D) := by
    rwa [inter_eq_self_of_subset_left (extensionRegion_subset_closure _)]
  obtain ⟨F, hF, he, _⟩ := exists_holomorphic_extension_of_local (f := f)
    (subset_extensionRegion hD) hG hopen (by
      rintro x ⟨⟨V, hV, hx, _, he⟩, _⟩
      exact ⟨V, hV, hx, he f hf⟩)
  exact ⟨F, hF, he⟩

/-- The open extension region is pseudoconvex when unweighted line extension
holds. The patch in the maximality criterion may initially miss a prescribed
point of the original domain. -/
theorem pseudoconvex_extensionRegion [FiniteDimensional ℂ E] (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) : IsPseudoconvex (extensionRegion D) := by
  apply pseudoconvex_of_maximal (isOpen_extensionRegion D)
  intro W V hW hV hw hs hc he
  have hw' : (W ∩ D).Nonempty := by
    obtain ⟨x, hx⟩ := hw
    exact mem_closure_iff_nhds.mp (extensionRegion_subset_closure D (hs hx).1) W (hW.mem_nhds hx)
  have hs' : W ∩ D ⊆ V ∩ D := inter_subset_inter_left _ (hs.trans inter_subset_right)
  have he' : ContinuesFrom D (W ∩ D) V := by
    intro f hf
    obtain ⟨F, hF, hFD⟩ := extendsHolomorphic_extensionRegion hD.isOpen f hf
    obtain ⟨g, hg, hgF⟩ := he F hF
    exact ⟨g, hg, fun _ hx => (hgF hx.1).trans (hFD hx.2)⟩
  obtain ⟨hfull, hd⟩ := he'.propagate hD hl hV hc (hW.inter hD.isOpen) hw' hs'
  exact fun x hx => ⟨V, hV, hx, hd, hfull⟩

/-- Theorem 3.4. Unweighted extension from lines gives a bounded schlicht
envelope in the closure of the domain, with polar defects on all reached
line components. -/
theorem envelope_of_lines [FiniteDimensional ℂ E] (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) :
    IsEnvelope D (extensionRegion D) ∧
      Presentation D (extensionRegion D) (extensionRegion D \ D) := by
  have hs := subset_extensionRegion hD.isOpen
  have hd := extensionRegion_subset_closure D
  have hc := hD.isConnected.subset_closure hs hd
  have he := extendsHolomorphic_extensionRegion hD.isOpen
  have hpc := pseudoconvex_extensionRegion hD hl
  have hG := hpc.isOpen
  have heq : D = extensionRegion D \ (extensionRegion D \ D) := (sdiff_sdiff_cancel_left hs).symm
  have hpol := (lineDefects_of_extension hD hl he).polarOnLines hG heq
  refine ⟨⟨hpc, hc, hs, he⟩, ⟨hG, hc, hD.isBounded.closure.subset hd⟩, hpc, sdiff_subset,
    ?_, heq ▸ hD.isOpen, hpol, heq⟩
  intro ha
  obtain ⟨x, hx⟩ := hD.isConnected.nonempty
  exact ((show x ∈ extensionRegion D \ D from ha.symm ▸ hs hx)).2 hx

end OTConverse
