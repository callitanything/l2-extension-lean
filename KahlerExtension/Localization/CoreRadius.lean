module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

/-!
# Keeping the large levels away from the boundary

Compactness at the start of Lemma 6.1 allows a radial cutoff.
-/

public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
  {G : Set E} {p : E} {r t : ℝ} {q : E → ℝ}

/-- Let G be open and q continuous on the closed r-ball about p, with q < t at the boundary
points outside G. Then there is 0 < a < r such that every point of the closed ball at distance at
least a from p with q ≥ t lies in G. -/
theorem compact_core_radius (hG : IsOpen G) (hr : 0 < r)
    (hq : ContinuousOn q (closedBall p r))
    (hb : ∀ z ∈ sphere p r, z ∉ G → q z < t) :
    ∃ a : ℝ, 0 < a ∧ a < r ∧ ∀ z ∈ closedBall p r, a ≤ dist z p → t ≤ q z → z ∈ G := by
  let K := (closedBall p r ∩ q ⁻¹' Ici t) ∩ Gᶜ
  have hKclosed : IsClosed K := (hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici).inter hG.isClosed_compl
  have hK : IsCompact K := (isCompact_closedBall p r).of_isClosed_subset hKclosed (fun z hz => hz.1.1)
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
    have hzlt : dist z p < r := by
      have hzle : dist z p ≤ r := hz.1.1
      by_contra hn
      have hzeq : dist z p = r := le_antisymm hzle (le_of_not_gt hn)
      have hzs : z ∈ sphere p r := hzeq
      exact (not_lt_of_ge hz.1.2) (hb z hzs hz.2)
    let a := (dist z p + r) / 2
    have ha : 0 < a := by dsimp [a]; linarith [dist_nonneg (x := z) (y := p)]
    have har : a < r := by dsimp [a]; linarith
    refine ⟨a, ha, har, ?_⟩
    intro y hy hay hty
    by_contra hyG
    have hyK : y ∈ K := ⟨⟨hy, hty⟩, hyG⟩
    have hle : dist y p ≤ dist z p := hmax hyK
    dsimp [a] at hay
    linarith
  · refine ⟨r / 2, by positivity, by linarith, ?_⟩
    intro y hy hay hty
    by_contra hyG
    exact hne ⟨y, ⟨⟨hy, hty⟩, hyG⟩⟩

end KahlerExtension
