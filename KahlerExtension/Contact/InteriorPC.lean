module

public import KahlerExtension.Contact.Configuration.FirstBall
public import KahlerExtension.Contact.PlaneEstimates.ContactInterior
public import KahlerExtension.Ambient.AmbientPolar
public import KahlerExtension.Contact.PlaneEstimates.AEPolar
public import KahlerExtension.Localization.PlaneCapacity
public import KahlerExtension.Ambient.FromClassical
public import KahlerExtension.Ambient.Separate
public import KahlerExtension.Contact.Weights.ContactWeights

/-!
# Pseudoconvexity after locating the contact by plane tests

For Theorem 1.2 first work in the full ambient space. The conclusion
of (5.1) for the full complement puts the open positive set near
the center inside the closure of the given domain. This argument
uses no exterior division hypothesis.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {T : E → E →L[ℂ] E}

/-- Pseudoconvexity of the ambient region, conditional on the smooth capacity tests
`HasPlaneCapacity E` on complex two-planes. The set `D` is bounded, and `T` is smooth, positive
definite and classically closed on `D`, with a complete path distance on each connected component.
-/
theorem IsClassicallyClosed.pseudoconvex_of_plane_capacity [Nontrivial E]
    (h : IsClassicallyClosed D T) (hT : ContDiffOn ℝ ∞ T D)
    (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (T z) v)
    (hd : IsCompleteOnComponents D T) (hb : Bornology.IsBounded D)
    (hcap : HasPlaneCapacity E) :
    IsPseudoconvex (ambientRegion (complexVolume E) D T) := by
  have hD := hd.isOpen
  have hG := isOpen_ambientRegion (complexVolume E) D T
  have hGb : Bornology.IsBounded (ambientRegion (complexVolume E) D T) :=
    hb.closure.subset ((ambientRegion_subset (complexVolume E) D T).trans interior_subset)
  have hcut := hd.hasSmoothCutoffs hT.continuousOn hp
  obtain ⟨hDG, he⟩ := h.extendsPSH_ambientRegion (μ := complexVolume E) (hT.of_le (by simp)) hp hd
  by_contra hn
  obtain ⟨p, r, q, ht⟩ := exists_unrestricted_contact hG hGb hn
  have hpolar := fun (P : Submodule ℂ E) (_ : Module.finrank ℂ P = 2) =>
    ambient_polar_ae hD hT (formValue_nonneg_of_pos hp) hcut P
  have hs := hcap.localization.sections hD isOpen_univ (subset_univ _) hT hp h hcut
  have hpol := ht.polar_sections_of_ae hD hpolar hs
  have hpI := ht.interior_of_polar hpol
  obtain ⟨N, hN, hpN, heN⟩ := ht.smooth_estimates_of_polar hG hD hpol
  have hclosed := (metric_contact hD hN hT (formValue_nonneg_of_pos hp) h heN).2
  have hpD : p ∈ closure D := interior_subset hpI
  obtain ⟨d, hd', _, htests⟩ := ht.common_tests hG (ht.normalized_poles hD hpol)
  have hdnear : ball p d ∈ 𝓝 p := ball_mem_nhds p hd'
  obtain ⟨R, hR, hsub, hnull, χ, hχ⟩ :=
    energy_ball hD hT.continuousOn (formValue_nonneg_of_pos hp) hcut hclosed.1 hpN hpD hdnear
  obtain ⟨V, hV, hVweights⟩ := htests.extend_weights hD hG hDG he hdnear
    isBounded_ball hpD isOpen_ball (mem_ball_self hR) hsub hnull hχ
  have hmem := hclosed.mem_region hpI (hN.mem_nhds hpN) hV hVweights
  exact ht.2.1 hmem

end KahlerExtension
