module

public import OTConverse.Lines.Geometry

/-!
# Propagation from balls

The local line condition gives density on every reached component.
We also keep track of the connected component of the original open
set on which two continuations are known to agree.
-/

public section

noncomputable section

open Metric Set Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E]
  {D G A T : Set E}

/-- If an open connected set meets a set that is dense in every ball
inside the open set meeting it, the latter set is dense throughout. -/
theorem dense_of_reached_balls (hG : IsOpen G) (hc : IsConnected G) (hn : (G ∩ T).Nonempty)
    (h : ∀ x : E, ∀ r : ℝ, ball x r ⊆ G → (ball x r ∩ T).Nonempty →
      ball x r ⊆ closure T) : G ⊆ closure T := by
  have ho : IsOpen (G ∩ closure T) := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hG x hx.1
    obtain ⟨y, hyb, hyT⟩ := (mem_closure_iff_nhds.mp hx.2) _ (ball_mem_nhds x hr)
    exact ⟨r, hr, subset_inter hs (h x r hs ⟨y, hyb, hyT⟩)⟩
  obtain ⟨p, hp, hpt⟩ := hn
  have hs := hc.isPreconnected.subset_of_closure_inter_subset ho
    ⟨p, hp, hp, subset_closure hpt⟩ (by
      intro x hx
      exact ⟨hx.2, closure_minimal inter_subset_right isClosed_closure hx.1⟩)
  exact hs.trans inter_subset_right

/-- Density and connectedness on balls that meet one component force
the whole intersection to lie in that component. -/
theorem component_of_reached_balls (hD : IsOpen D) (hG : IsOpen G) (hc : IsConnected G)
    {p : E} (hp : p ∈ G ∩ D) (hT : T = connectedComponentIn (G ∩ D) p)
    (h : ∀ x : E, ∀ r : ℝ, ball x r ⊆ G → (ball x r ∩ T).Nonempty →
      IsConnected (ball x r ∩ D) ∧ ball x r ⊆ closure (ball x r ∩ D)) :
    G ∩ D ⊆ T ∧ G ⊆ closure T := by
  subst T
  let T := connectedComponentIn (G ∩ D) p
  have hi (x : E) (r : ℝ) (hs : ball x r ⊆ G) (hn : (ball x r ∩ T).Nonempty) :
      ball x r ∩ D ⊆ T := by
    have hcnt := (h x r hs hn).1
    obtain ⟨y, hyb, hyt⟩ := hn
    have hyD := (connectedComponentIn_subset _ _ hyt).2
    have hc' : IsPreconnected ((ball x r ∩ D) ∪ T) :=
      IsPreconnected.union y ⟨hyb, hyD⟩ hyt hcnt.isPreconnected isPreconnected_connectedComponentIn
    exact subset_union_left.trans (hc'.subset_connectedComponentIn
      (Or.inr (mem_connectedComponentIn hp))
      (union_subset (inter_subset_inter_left D hs) (connectedComponentIn_subset _ _)))
  have hd := dense_of_reached_balls (T := T) hG hc ⟨p, hp.1, mem_connectedComponentIn hp⟩
    fun x r hs hn => (h x r hs hn).2.trans (closure_mono (hi x r hs hn))
  refine ⟨?_, hd⟩
  intro x hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hG.inter hD) x hx
  obtain ⟨y, hyb, hyT⟩ := (mem_closure_iff_nhds.mp (hd hx.1)) _ (ball_mem_nhds x hr)
  exact hi x r (hs.trans inter_subset_left) ⟨y, hyb, hyT⟩ ⟨mem_ball_self hr, hx.2⟩

variable [InnerProductSpace ℂ E]

/-- Every convex open subset of the ambient set meeting the original
domain meets it in a connected dense open subset. -/
theorem LineDefects.connected_dense (h : LineDefects D G) (hD : IsOpen D)
    {B : Set E} (hB : IsOpen B) (hb : Convex ℝ B) (hs : B ⊆ G)
    (hn : (B ∩ D).Nonempty) : IsConnected (B ∩ D) ∧ B ⊆ closure (B ∩ D) := by
  obtain ⟨p, hp⟩ := hn
  apply connected_dense_of_lines_through hD hB hb hp
  intro L
  have hz : (0 : ℂ) ∈ sectionMap p L ⁻¹' B ∩ sectionMap p L ⁻¹' D := by
    simpa [sectionMap] using hp
  exact h p L _ (hB.preimage (sectionMap_isometry p L).continuous)
    ((convex_section hb p L).isConnected ⟨_, hz.1⟩) (preimage_mono hs) ⟨_, hz⟩

/-- Density from the line condition, including the case in which some
line components lie entirely in the omitted set. -/
theorem LineDefects.dense (h : LineDefects D G) (hD : IsOpen D) (hG : IsOpen G)
    (hc : IsConnected G) (hn : (G ∩ D).Nonempty) : G ⊆ closure D :=
  dense_of_reached_balls hG hc hn fun x r hs hne =>
    (h.connected_dense hD isOpen_ball (convex_ball x r) hs hne).2.trans
      (closure_mono inter_subset_right)

/-- The ambient set in a presentation lies in the closure of the original set. -/
theorem Presentation.dense (h : Presentation D G A) (hn : D.Nonempty) : G ⊆ closure D :=
  h.lines.dense (h.eq_sdiff.symm ▸ h.open_sdiff) h.domain.isOpen h.domain.isConnected
    (hn.mono (subset_inter h.subset_ambient Subset.rfl))

end OTConverse
