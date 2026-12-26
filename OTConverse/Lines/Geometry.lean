module

public import OTConverse.Basic.Implications
public import OTConverse.Plane.Connected
public import OTConverse.Plane.LocalPoles
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Line geometry of the omitted set

We pass between components and connected open subsets of a line.
A ball meeting the original domain is already filled densely by one
connected component as soon as the line condition holds through one
of its points. This also applies to local continuation from a patch.
-/

public section

noncomputable section

open Metric Set Filter Topology KahlerExtension

namespace OTConverse

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {D G A B : Set E}

/-- Affine sections preserve convexity. -/
theorem convex_section (h : Convex ℝ B) (p : E) (L : S →ₗᵢ[ℂ] E) :
    Convex ℝ (sectionMap p L ⁻¹' B) := by
  let T : S →ᵃ[ℝ] E := ⟨sectionMap p L, L.toLinearMap.restrictScalars ℝ, by
    intro x y
    simp [sectionMap, add_left_comm]⟩
  exact h.affine_preimage T

/-- Two distinct points have coordinates on a common affine complex line,
with the first point at the origin and the second on the positive real axis. -/
theorem exists_line_through {p x : E} (hne : x ≠ p) :
    ∃ L : ℂ →ₗᵢ[ℂ] E, sectionMap p L (‖x - p‖ : ℂ) = x := by
  refine ⟨LinearIsometry.toSpanSingleton ℂ E (NormedSpace.norm_normalize
    (sub_ne_zero.mpr hne)), ?_⟩
  simp [sectionMap, Complex.coe_smul, NormedSpace.norm_smul_normalize]

/-- Parametrizing a line within an affine section again parametrizes a line. -/
theorem sectionMap_comp (p : E) (L : S →ₗᵢ[ℂ] E) (q : S) (M : ℂ →ₗᵢ[ℂ] S) :
    sectionMap p L ∘ sectionMap q M = sectionMap (sectionMap p L q) (L.comp M) := by
  ext z
  simp [sectionMap, add_assoc]

/-- The condition on the omitted sets in line coordinates passes to every
affine section. There is no requirement on components missing the domain. -/
theorem LineDefects.section (h : LineDefects D G) (p : E) (L : S →ₗᵢ[ℂ] E) :
    LineDefects (sectionMap p L ⁻¹' D) (sectionMap p L ⁻¹' G) := by
  intro q M V hV hc hs hn
  rw [← preimage_comp, sectionMap_comp] at hs hn ⊢
  exact h _ _ V hV hc hs hn

/-- The component condition implies polarity on every connected open
subset of a line that meets the original domain. -/
theorem PolarOnLines.lineDefects (h : PolarOnLines G A)
    (hD : IsOpen D) (he : D = G \ A) : LineDefects D G := by
  intro p L V hV hc hs hn
  obtain ⟨z, hzV, hzD⟩ := hn
  have ht := hc.isPreconnected.subset_connectedComponentIn hzV hs
  have hm := (sectionMap_isometry p L).continuous
  apply IsPolar.global_of_sdiff _ hV (hD.preimage hm)
  rcases h p L z (hs hzV) with ha | ha
  · rw [he] at hzD
    exact (hzD.2 (ha (ht hzV))).elim
  apply ha.mono
  intro t ht'
  refine ⟨ht ht'.1, ?_⟩
  by_contra hn'
  apply ht'.2
  rw [he]
  exact ⟨hs ht'.1, hn'⟩

/-- Conversely, a component missing the original domain lies in the omitted
set, and every component meeting it has polar omitted part. -/
theorem LineDefects.polarOnLines (h : LineDefects D G) (hG : IsOpen G)
    (he : D = G \ A) : PolarOnLines G A := by
  intro a L t ht V
  have hv : V ⊆ sectionMap a L ⁻¹' G := connectedComponentIn_subset _ _
  by_cases hn : (V ∩ sectionMap a L ⁻¹' D).Nonempty
  · right
    have hp := h a L V (hG.preimage (sectionMap_isometry a L).continuous).connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr ht) hv hn
    apply isPolar_of_isPluripolar (hp.mono ?_)
    intro z hz
    rw [he]
    exact ⟨hz.1, fun h' => h'.2 hz.2⟩
  · left
    intro z hz
    by_contra hza
    apply hn
    rw [he]
    exact ⟨z, hz, hv hz, hza⟩

/-- The line condition attached to a presentation, in terms of the two domains. -/
theorem Presentation.lines (h : Presentation D G A) : LineDefects D G :=
  h.polar.lineDefects (h.eq_sdiff.symm ▸ h.open_sdiff) h.eq_sdiff

/-- In a convex open set, it suffices to know polarity on lines through
a single point of the original open set to obtain density and connectedness. -/
theorem connected_dense_of_lines_through (hD : IsOpen D) (hB : IsOpen B) (hb : Convex ℝ B)
    {p : E} (hp : p ∈ B ∩ D)
    (h : ∀ L : ℂ →ₗᵢ[ℂ] E, IsPluripolar ((sectionMap p L ⁻¹' B) \ (sectionMap p L ⁻¹' D))) :
    IsConnected (B ∩ D) ∧ B ⊆ closure (B ∩ D) := by
  let T := connectedComponentIn (B ∩ D) p
  have hpT : p ∈ T := mem_connectedComponentIn hp
  have hx (x : E) (hxb : x ∈ B) : (x ∈ D → x ∈ T) ∧ x ∈ closure (B ∩ D) := by
    by_cases hxp : x = p
    · subst x
      exact ⟨fun _ => hpT, subset_closure hp⟩
    obtain ⟨L, hL⟩ := exists_line_through hxp
    let f := sectionMap p L
    let U := f ⁻¹' B ∩ f ⁻¹' D
    have hf : Continuous f := (sectionMap_isometry p L).continuous
    have hi : f '' U ⊆ B ∩ D := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have hz : f 0 = p := by simp [f, sectionMap]
    have he : f (‖x - p‖ : ℂ) = x := hL
    constructor
    · intro hxd
      have hcnt : IsPreconnected U := preconnected_of_polar (hD.preimage hf)
        (hB.preimage hf) (convex_section hb p L).isPreconnected (h L)
      have hp' : p ∈ f '' U :=
        ⟨0, (show f 0 ∈ B ∩ D from hz.symm ▸ hp), hz⟩
      apply (hcnt.image f hf.continuousOn).subset_connectedComponentIn hp' hi
      exact ⟨_, (show f (‖x - p‖ : ℂ) ∈ B ∩ D from he.symm ▸ ⟨hxb, hxd⟩), he⟩
    · apply closure_mono hi
      apply image_closure_subset_closure_image hf
      exact ⟨_, dense_of_polar (hB.preimage hf) (h L) (show f (‖x - p‖ : ℂ) ∈ B
        from he.symm ▸ hxb), he⟩
  refine ⟨?_, fun x hxB => (hx x hxB).2⟩
  have heq : B ∩ D = T := Subset.antisymm
    (fun x hx' => (hx x hx'.1).1 hx'.2) (connectedComponentIn_subset _ _)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hp

end OTConverse
