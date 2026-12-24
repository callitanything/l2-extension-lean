module

public import KahlerExtension.Contact.PlaneEstimates.ContactCutoff
public import KahlerExtension.Contact.PlaneEstimates.OnPlane
public import KahlerExtension.Localization.Window
public import KahlerExtension.Foundations.Plane.Uniform
public import KahlerExtension.Contact.Metric.MetricContact

/-!
# A single constant before slicing

The smooth special cases in Lemma 6.1 have a common constant and
transition set. The normalized pole assumption is on positive levels
of the contact function. It contains no test form or mass estimate.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {D G U : Set E} {q : E → ℝ} {p : E} {r : ℝ}

/-- The open family and all constants are fixed before choosing a
direction. Both kinds of tests are available on the same translates. -/
def HasCommonPlaneTests (D N G : Set E) : Prop :=
  ∃ (F : Set E) (c s B : ℝ), IsCompact F ∧ F ⊆ G ∧ 0 < c ∧ 0 ≤ s ∧ 0 ≤ B ∧
    ∃ W : Set (E × E), IsOpen W ∧ W.Nonempty ∧
      ∀ f ∈ W, ∃ P : Submodule ℂ E, Module.finrank ℂ P = 2 ∧ f.1 ∈ P ∧ f.2 ∈ P ∧
        ∀ᵐ y ∂complexVolume ↥(Pᗮ),
          let L := sectionMap y.val P.subtypeₗᵢ
          HasPlaneMassTests (L ⁻¹' D) (L ⁻¹' N) (L ⁻¹' F) c s B ∧
            HasPlaneCutoffs (L ⁻¹' D) (L ⁻¹' N)

/-- For a contact ball with the normalized poles `HasContactPoles` and an open set `G`, a smaller
concentric ball has the mass tests and the cutoffs of Lemma 6.1 on almost every translate of the
planes of an open family, with one compact set and one set of constants. -/
theorem IsContactBall.common_tests (h : IsContactBall U G p r q)
    (hG : IsOpen G) (hp : HasContactPoles D p r q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ HasCommonPlaneTests D (ball p ρ) G := by
  obtain ⟨ρ, θ, hρ, hρr, hθsmooth, hθc, hθs, hθb, hθn, hFc, hFG⟩ := h.cutoff hG
  have hθ : ContDiff ℝ 2 θ := hθsmooth.of_le (by simp)
  obtain ⟨hpU, hpG, hr, hrU, hq, hqp, hboundary, hplanes⟩ := h
  obtain ⟨c, hc, W, hW, hWne, hWplanes⟩ := hplanes
  have hq2 : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z := by
    intro z hz
    exact ((hq z (ball_subset_closedBall hz)).self_of_nhds).of_le (by simp)
  obtain ⟨u, hu, he⟩ := smooth_window hr hθc hθs hq2
  obtain ⟨B, hB, hBlevi⟩ := compact_levi_bound hθ hθc
  obtain ⟨m, hm⟩ := hθc.exists_bound_of_continuousOn hu.continuous.continuousOn
  let s := max m 0
  have hs : 0 ≤ s := le_max_right _ _
  have hup : ∀ z ∈ tsupport θ, q z ≤ s := by
    intro z hz
    rw [← (he z hz).1]
    exact (le_trans (le_abs_self (u z)) (by simpa only [Real.norm_eq_abs] using hm z hz)).trans (le_max_left _ _)
  have ht : 0 < q p / 3 := by positivity
  refine ⟨ρ, hρ, hρr, tsupport (fderiv ℝ θ) ∩ {z | q p / 3 ≤ q z},
    3 * (q p / 3 / 2) ^ 2 * c, s ^ 3, B, hFc, hFG, by positivity, by positivity, hB,
    W, hW, hWne, ?_⟩
  intro f hf
  obtain ⟨P, hd, hf1, hf2, hl⟩ := hWplanes f hf
  refine ⟨P, hd, hf1, hf2, ?_⟩
  apply hp.tests_on_plane hθ hθc hθs
    (fun z => (hθb z).1) ?_ hBlevi (Subset.rfl) ht hc hs hu he hup hd hl
  intro z hz
  exact hθn z (ball_subset_closedBall hz)

/-- For a contact ball with the normalized poles `HasContactPoles` and open sets `G` and `D`,
there are a smaller concentric ball, a compact set `F ⊆ G`, a finite constant and an open family
of two-planes for which both estimates for smooth forms in `HasSmoothPlaneEstimates` hold on
almost every translate. The ball, the compact set and the constant are chosen before the plane. -/
theorem IsContactBall.common_plane_estimates (h : IsContactBall U G p r q)
    (hG : IsOpen G) (hD : IsOpen D) (hp : HasContactPoles D p r q) :
    ∃ (ρ : ℝ) (F : Set E) (C : ENNReal), 0 < ρ ∧ ρ < r ∧ IsCompact F ∧
      F ⊆ G ∧ C < ⊤ ∧ ∃ W : Set (E × E), IsOpen W ∧ W.Nonempty ∧
        ∀ f ∈ W, ∃ P : Submodule ℂ E, Module.finrank ℂ P = 2 ∧ f.1 ∈ P ∧ f.2 ∈ P ∧
          ∀ᵐ y ∂complexVolume ↥(Pᗮ),
            let L := sectionMap y.val P.subtypeₗᵢ
            HasSmoothPlaneEstimates (L ⁻¹' D) (L ⁻¹' ball p ρ) (L ⁻¹' F) C := by
  obtain ⟨ρ, hρ, hρr, F, c, s, B, hFc, hFG, hc, hs, hB, W, hW, hWne, hplanes⟩ :=
    h.common_tests hG hp
  let C := ENNReal.ofReal ((2 * c)⁻¹) * ENNReal.ofReal (2 * s * B)
  refine ⟨ρ, F, C, hρ, hρr, hFc, hFG,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, W, hW, hWne, ?_⟩
  intro f hf
  obtain ⟨P, hd, hf1, hf2, ht⟩ := hplanes f hf
  refine ⟨P, hd, hf1, hf2, ?_⟩
  filter_upwards [ht] with y hy
  have hmap := (sectionMap_isometry y.val P.subtypeₗᵢ).continuous
  exact smooth_estimates_of_tests hy.1 hy.2 hd (isOpen_ball.preimage hmap)
    (hD.preimage hmap) (hFc.measurableSet.preimage hmap.measurable) hc hs hB

/-- For a contact ball with the normalized poles `HasContactPoles` and open sets `G` and `D`, the
center has an open neighborhood on which `HasSmoothContactEstimates` holds. -/
theorem IsContactBall.smooth_estimates (h : IsContactBall U G p r q)
    (hG : IsOpen G) (hD : IsOpen D) (hp : HasContactPoles D p r q) :
    ∃ N, IsOpen N ∧ p ∈ N ∧ HasSmoothContactEstimates D N G := by
  obtain ⟨ρ, F, C, hρ, hρr, hF, hFG, hC, W, hW, hWne, hplanes⟩ :=
    h.common_plane_estimates hG hD hp
  refine ⟨ball p ρ, isOpen_ball, mem_ball_self hρ, F, hF, hFG, W, hW, hWne, ?_⟩
  intro f hf
  obtain ⟨P, hd, h1, h2, he⟩ := hplanes f hf
  exact ⟨P, h1, h2, C, hC, he⟩

end KahlerExtension
