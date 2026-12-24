module

public import KahlerExtension.Localization.ComparisonBound
public import KahlerExtension.Localization.LevelGeometry

/-!
# Smooth comparison for a compact obstacle

Take one extremal approximation with small mass on the error set.
Only then choose the neighborhood and the test witnessing positive
capacity. This is the quantitative step of Proposition 4.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {a b : E} {Q : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : E} {r : ℝ} {q β : E → ℝ} {t δ d ε : ℝ} {A J : Set E}

/-- Assume the extremal property `HasSmoothExtremals` of the ball, on which q is C² with
nonnegative Levi form. Let S be a set in the interior of the obstacle A on which q ≥ 4t, such
that every open neighborhood of S in a smaller concentric ball carries a bounded test with
integral of its density at least d. Assume q ≤ 2t or β ≥ 3/4 at each point of A, and δ q ≤ 1/4 on
the ball. Then for every ε > 0 there is a bounded smooth plurisubharmonic test u on Q, vanishing
near the compact set J with S ⊆ J, such that (δ t / 2)⁵ d is at most ε plus twice the integral of
β times the density of u. -/
theorem extremal_mass (hext : HasSmoothExtremals μ a b p r)
    (hdet : ∀ s : ℝ, 0 < s → s < r →
      ∀ V : Set E, IsOpen V → S ⊆ V → V ⊆ ball p s →
        ∃ w : E → ℝ, IsUnitLeviTest (closedBall p s) w ∧
          d ≤ ∫ z in V, planeMongeAmpere w a b z ∂μ)
    (ht : 0 < t) (hδ : 0 < δ) (hq : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z)
    (hl : ∀ z ∈ ball p r, ∀ v, 0 ≤ leviValue q z v)
    (hupper : ∀ z ∈ ball p r, δ * q z ≤ 1 / 4)
    (hA : IsCompact A) (hAr : A ⊆ ball p r) (hJ : IsCompact J) (hJA : J ⊆ interior A)
    (hAQ : ∀ z ∈ A, q z ≤ 2 * t ∨ 3 / 4 ≤ β z)
    (hSJ : S ⊆ J) (hSq : ∀ z ∈ S, 4 * t ≤ q z)
    (hβ : ContDiff ℝ 2 β) (hβ0 : ∀ z, 0 ≤ β z)
    (hQ : IsCompact Q) (hQr : Q ⊆ ball p r) (hβQ : tsupport β ⊆ Q) (hε : 0 < ε) :
    ∃ u : E → ℝ, IsUnitLeviTest Q u ∧ (∀ z ∈ J, z ∉ tsupport u) ∧
      (δ * (t / 2)) ^ 5 * d ≤ 2 * (∫ z, β z * planeMongeAmpere u a b z ∂μ) + ε := by
  obtain ⟨s, hs, hsr, hAs, hQs, he⟩ := hext A hA hAr Q hQ hQr
  have hqcont : ContinuousOn q (closedBall p s) := by
    intro z hz
    exact (hq z (closedBall_subset_ball hsr hz)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hLA, hLq⟩ := exists_compact_error ht hβ.continuous hqcont hAQ
  obtain ⟨u, hu, hus, huJ, huL⟩ := he J L hJ hJA hL hLA ε hε
  have hSs : S ⊆ ball p s := hSJ.trans (hJA.trans (interior_subset.trans hAs))
  obtain ⟨V, hV, hSV, hVs, hlow⟩ := exists_comparison_open ht hSs hqcont
    (fun z hz => ⟨hSq z hz, huJ z (hSJ hz)⟩)
  obtain ⟨w, hw, hd⟩ := hdet s hs hsr V hV hSV hVs
  have hβc : HasCompactSupport β := hQ.of_isClosed_subset (isClosed_tsupport _) hβQ
  have hβs : tsupport β ⊆ ball p s := hβQ.trans hQs
  have hb := comparison_bound (μ := μ) ht hδ hs hsr hq hl hupper hu hus hβ hβc hβs hβ0
    hL (hLA.trans sdiff_subset) hLq hV hVs hlow hw hd
  refine ⟨u, ⟨hu.1, fun z hz => hu.2 z (ball_subset_closedBall (hQs hz))⟩, huJ, ?_⟩
  linarith

end KahlerExtension
