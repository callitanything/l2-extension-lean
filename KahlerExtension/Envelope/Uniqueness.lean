module

public import KahlerExtension.Ambient.RegionHol
public import KahlerExtension.Ambient.Geometry

/-!
# Comparison of ambient domains by holomorphic division

For Corollary 1.3 use the division property of the ambient
pseudoconvex domain and of each pseudoconvex competitor.
Lemmas 5.2 and 5.3 provide all holomorphic extensions on the union.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U G : Set E} {A : E → E →L[ℂ] E}

omit [MeasurableSpace E] in
/-- Let `G` and `U` be connected open sets that contain the nonempty open set `D`, and suppose
that every holomorphic function on `D` extends to each of them. If each of the two sets has a
division identity at every point outside it, then `G = U`. -/
theorem ExtendsHolomorphic.eq_of_hasDivisionAt (he : ExtendsHolomorphic D G)
    (he' : ExtendsHolomorphic D U)
    (hD : IsOpen D) (hne : D.Nonempty) (hDG : D ⊆ G) (hDU : D ⊆ U)
    (hG : IsOpen G) (hcG : IsPreconnected G) (hU : IsOpen U) (hcU : IsPreconnected U)
    (hg : ∀ y ∉ G, HasDivisionAt G y) (hu : ∀ y ∉ U, HasDivisionAt U y) : G = U := by
  apply Subset.antisymm
  · exact he.subset_of_hasDivisionAt hD hne hDU hDG hG hcG hu
  · exact he'.subset_of_hasDivisionAt hD hne hDG hDU hU hcU hg

variable [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Existence and uniqueness in Corollary 1.3, conditional on two inputs. Let `D` be a bounded
connected open set whose form is closed in the sense of distributions, continuous and nonnegative,
with smooth cutoffs. If the ambient region is pseudoconvex, and every pseudoconvex domain has a
division identity at every point outside it, then exactly one pseudoconvex domain contains `D` and
carries extensions of all holomorphic functions on `D`. -/
theorem IsClosedZeroExtension.unique_region (hform : IsClosedZeroExtension μ D D A)
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hc : IsConnected D) (hb : Bornology.IsBounded D)
    (hg : IsPseudoconvex (ambientRegion μ D A))
    (hdiv : ∀ Ω : Set E, IsPseudoconvex Ω → IsConnected Ω → ∀ y ∉ Ω, HasDivisionAt Ω y) :
    ∃! Ω : Set E, IsPseudoconvex Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧ ExtendsHolomorphic D Ω := by
  have hgeom := hform.ambientRegion_geometry hD hc hb
  have hGconn := hgeom.2.1
  have hDG := hgeom.2.2.2.1
  have he := hform.extendsHolomorphic_ambientRegion hs hD hA hp hb
  refine ⟨ambientRegion μ D A, ⟨hg, hGconn, hDG, he⟩, ?_⟩
  intro Ω hΩ
  exact (he.eq_of_hasDivisionAt hΩ.2.2.2 hD hc.nonempty hDG hΩ.2.2.1
    hg.isOpen hGconn.isPreconnected hΩ.1.isOpen hΩ.2.1.isPreconnected
    (hdiv _ hg hGconn) (hdiv _ hΩ.1 hΩ.2.1)).symm

end KahlerExtension
