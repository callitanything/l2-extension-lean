module

public import OTConverse.Envelope.Holomorphy
public import OTConverse.Lines.Dense
public import OTConverse.Plane.Obstruction

/-!
# Propagating simultaneous continuation from a patch

Let holomorphic functions on a bounded domain with unweighted line
extension have continuations from one patch to a connected open set.
On every line through the patch the planar obstruction gives polarity.
Density and connectedness on balls then force agreement on the full
intersection. This is the local step in Theorem 3.4.
-/

public section

noncomputable section

open Metric Set Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D V W : Set E}

/-- The affine parametrization of a complex section is holomorphic. -/
theorem differentiable_sectionMap {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (a : E) (L : S →ₗᵢ[ℂ] E) : Differentiable ℂ (sectionMap a L) :=
  L.toContinuousLinearMap.differentiable.const_add a

/-- A connected open piece of a line in a continuation region has
polar defect if it meets the patch of agreement. -/
theorem ContinuesFrom.polar (he : ContinuesFrom D W V) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hW : IsOpen W) (hs : W ⊆ D)
    (a : E) (L : ℂ →ₗᵢ[ℂ] E) {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    (huv : U ⊆ sectionMap a L ⁻¹' V) (hn : (U ∩ sectionMap a L ⁻¹' W).Nonempty) :
    IsPluripolar (U \ sectionMap a L ⁻¹' D) := by
  let i := sectionMap a L
  let X := i ⁻¹' D
  let Y := U ∩ i ⁻¹' W
  have hi : Isometry i := sectionMap_isometry a L
  have hX : IsOpen X := hD.isOpen.preimage hi.continuous
  have hY : IsOpen Y := hU.inter (hW.preimage hi.continuous)
  have hyx : Y ⊆ X := inter_subset_right.trans (preimage_mono hs)
  have hx : X.Nonempty := hn.mono hyx
  apply isPluripolar_of_open_cover
  intro z hz
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz.1)
  let K := closedBall z r ∩ Xᶜ
  have hK : IsCompact K := (isCompact_closedBall z r).inter_right hX.isClosed_compl
  have hku : K ⊆ U := inter_subset_left.trans hb
  have hdis : Disjoint K X := disjoint_left.mpr fun _ hw => hw.2
  refine ⟨ball z r, isOpen_ball, mem_ball_self hr, IsPluripolar.mono (S := K) ?_ ?_⟩
  · apply polar_of_continuation hX (hi.antilipschitzWith.isBounded_preimage hD.isBounded)
      hU hc hY hn hyx inter_subset_left hK hku hdis
    intro f hf hint
    obtain ⟨g, hg, hg'⟩ := hl a L hx f hf hint
    obtain ⟨F, hF, hF'⟩ := he g hg
    refine ⟨F ∘ i, hF.comp (differentiable_sectionMap a L).differentiableOn huv, ?_⟩
    intro t ht
    exact (hF' ht.2).trans (hg' (hyx ht))
  · intro t ht
    exact ⟨ball_subset_closedBall ht.1, ht.2.2⟩

/-- Simultaneous continuation from a nonempty open patch in a connected
open set agrees on the entire intersection. In particular the original
domain is dense there. -/
theorem ContinuesFrom.propagate (he : ContinuesFrom D W V) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hV : IsOpen V) (hc : IsConnected V)
    (hW : IsOpen W) (hw : W.Nonempty) (hs : W ⊆ V ∩ D) :
    ContinuesFrom D (V ∩ D) V ∧ V ⊆ closure D := by
  obtain ⟨p, hp⟩ := hw
  let T := connectedComponentIn (V ∩ D) p
  have hT : IsOpen T := (hV.inter hD.isOpen).connectedComponentIn
  have ht : T ⊆ V ∩ D := connectedComponentIn_subset _ _
  have hpt : p ∈ T := mem_connectedComponentIn (hs hp)
  have heT : ContinuesFrom D T V := by
    intro f hf
    obtain ⟨F, hF, hFW⟩ := he f hf
    refine ⟨F, hF, eqOn_of_agreement_open hT isPreconnected_connectedComponentIn
      (hF.mono (ht.trans inter_subset_left)) (hf.mono (ht.trans inter_subset_right))
      (hW.inter hT) ⟨p, hp, hpt⟩ inter_subset_right (hFW.mono inter_subset_left)⟩
  have hh (x : E) (r : ℝ) (hb : ball x r ⊆ V) (hn : (ball x r ∩ T).Nonempty) :
      IsConnected (ball x r ∩ D) ∧ ball x r ⊆ closure (ball x r ∩ D) := by
    obtain ⟨q, hqb, hqt⟩ := hn
    apply connected_dense_of_lines_through hD.isOpen isOpen_ball (convex_ball x r)
      (p := q) ⟨hqb, (ht hqt).2⟩
    intro L
    have hz : (0 : ℂ) ∈ sectionMap q L ⁻¹' ball x r ∩ sectionMap q L ⁻¹' T := by
      simp [sectionMap, hqb, hqt]
    exact heT.polar hD hl hT (ht.trans inter_subset_right) q L
      (isOpen_ball.preimage (sectionMap_isometry q L).continuous)
      ((convex_section (convex_ball x r) q L).isConnected ⟨_, hz.1⟩)
      (preimage_mono hb) ⟨_, hz⟩
  obtain ⟨hv, hd⟩ := component_of_reached_balls hD.isOpen hV hc (hs hp) (T := T) rfl hh
  refine ⟨?_, hd.trans (closure_mono (ht.trans inter_subset_right))⟩
  intro f hf
  obtain ⟨F, hF, hFt⟩ := heT f hf
  exact ⟨F, hF, hFt.mono hv⟩

/-- Simultaneous extension from the original domain to a larger set gives
the line condition there. -/
theorem lineDefects_of_extension (hD : IsBoundedDomain D) (hl : ExtendsLines D (fun _ => 0))
    (he : ExtendsHolomorphic D V) : LineDefects D V := by
  have hw : ContinuesFrom D D V := he
  intro p L U hU hc hs hn
  exact hw.polar hD hl hD.isOpen Subset.rfl p L hU hc hs hn

end OTConverse
