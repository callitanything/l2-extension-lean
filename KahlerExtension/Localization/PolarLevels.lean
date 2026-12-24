module

public import KahlerExtension.Localization.CompactLevel
public import KahlerExtension.Localization.PositiveLevels
public import KahlerExtension.Localization.MetricLocalization

/-!
# Localization from smooth capacity tests

Proposition 4.1 with a smooth bounded potential test in the two
uses of Lemma 2.2. The given metric enters via closedness and
the sequence of smooth cutoffs. The positive level result does
not require strictness in the Levi inequality.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {T : E → E →L[ℂ] E} {a b : E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : E} {r : ℝ} {q : E → ℝ}

/-- Let D be open with a C¹ closed form that has cutoffs as in Lemma 3.1(a), and let q be
continuous on the closed ball, C² with nonnegative Levi form inside, and negative at boundary
points outside D. Given the two capacity properties of the ball in the orthonormal frame a, b,
the set of points of the open ball outside D where q > 0 is pluripolar. -/
theorem polar_of_smooth_capacity
    (hdet : DetectsNonpolarCompacts μ a b p r) (hext : HasSmoothExtremals μ a b p r)
    (ha : ‖a‖ = 1) (hbn : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hD : IsOpen D) (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hcut : HasSmoothCutoffs D T) (hr : 0 < r)
    (hq : ContinuousOn q (closedBall p r))
    (hq2 : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z)
    (hl : ∀ z ∈ ball p r, ∀ v, 0 ≤ leviValue q z v)
    (hb : ∀ z ∈ sphere p r, z ∉ D → q z < 0) :
    IsPluripolar {z | z ∈ ball p r ∧ z ∉ D ∧ 0 < q z} := by
  apply polar_of_compact_levels hD hq hb
  intro t ht S hS hSr hSq
  exact compact_level_polar hdet hext ha hbn hab hD hT hc hcut hr ht hq hq2 hl
    (fun z hz hzD => (hb z hz hzD).trans ht) hS hSr hSq

end KahlerExtension
