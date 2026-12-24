module

public import KahlerExtension.Foundations.MongeAmpere.Detection
public import KahlerExtension.Foundations.MongeAmpere.Extremal
public import KahlerExtension.Localization.PlaneCapacity
public import KahlerExtension.Contact.InteriorPC

/-!
# Plane localization and pseudoconvexity of the ambient region

The two smooth tests used in Proposition 4.1 follow in every
two-plane. The conclusion of (5.1) for the full complement locates
the center of the unrestricted contact ball. The pseudoconvexity
claim in Theorem 1.2 follows from the metric hypotheses.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {T : E → E →L[ℂ] E}

/-- The smooth tests of Lemma 2.2 on every complex two-plane, from the statements
in every dimension with a frame of two vectors. -/
theorem hasPlaneCapacity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] : HasPlaneCapacity E := by
  intro P hP p r hr
  let : Nontrivial P := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ P)
  let b : OrthonormalBasis (Fin 2) ℂ P := (stdOrthonormalBasis ℂ P).reindex (finCongr hP)
  have hb (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (L : Set P) :
      (∫ z in L, planeMongeAmpere u (b 0) (b 1) z ∂(complexVolume P)) =
        16 * ∫ z in L, frameMA b u z ∂(complexVolume P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => planeMongeAmpere_eq_frameMA hu b z)
  refine ⟨b 0, b 1, b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1,
    b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), ?_, ?_⟩
  · intro K hK hKr hn
    obtain ⟨d, hd, h⟩ := detectsFullCompacts (complexVolume P) b p r K hK hKr hn
    refine ⟨16 * d, by positivity, fun s hs hsr V hV hKV hVs => ?_⟩
    obtain ⟨w, hw, hdw⟩ := h s hs hsr V hV hKV hVs
    exact ⟨w, hw, by rw [hb w hw.1]; linarith⟩
  · intro A hA hAr S hS hSr
    obtain ⟨s, hs, hsr, hAs, hSs, h⟩ := hasFullExtremals b p hr A hA hAr S hS hSr
    refine ⟨s, hs, hsr, hAs, hSs, fun F L hF hFA hL hLA ε hε => ?_⟩
    obtain ⟨u, hu, h1, h2, h3⟩ := h F L hF hFA hL hLA (ε / 16) (by positivity)
    exact ⟨u, hu, h1, h2, by rw [hb u hu.1]; linarith⟩

/-- Pseudoconvexity in Theorem 1.2. Let `D` be bounded and let the field `T` be smooth, positive
definite and classically closed on `D`, with a complete path distance on each connected component.
Then the ambient region is pseudoconvex. The ambient space has positive dimension, and dimension
one is allowed. -/
theorem IsClassicallyClosed.isPseudoconvex_ambientRegion [Nontrivial E]
    (h : IsClassicallyClosed D T) (hT : ContDiffOn ℝ ∞ T D)
    (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (T z) v)
    (hd : IsCompleteOnComponents D T) (hb : Bornology.IsBounded D) :
    IsPseudoconvex (ambientRegion (complexVolume E) D T) := by
  exact h.pseudoconvex_of_plane_capacity hT hp hd hb (hasPlaneCapacity E)

end KahlerExtension
