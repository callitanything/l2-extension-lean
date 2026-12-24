module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# A central ball and a compact set in the ambient region

The cutoff is constant on an inner ball and supported in
the contact ball in Lemma 6.1. Its derivative can meet the high
levels only inside the original ambient region.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : Set E} {θ q : E → ℝ} {p : E} {a r t : ℝ}

/-- Let q be continuous on the closed r-ball about p, and let θ have compact support in the open
ball and differential supported at distance at least a from p. If every point of the closed ball
with distance at least a from p and q ≥ t lies in G, then the part of the support of dθ where
q ≥ t is a compact subset of G. -/
theorem contact_level_compact (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ ball p r)
    (he : ∀ z ∈ tsupport (fderiv ℝ θ), a ≤ dist z p)
    (hq : ContinuousOn q (closedBall p r))
    (h : ∀ z ∈ closedBall p r, a ≤ dist z p → t ≤ q z → z ∈ G) :
    IsCompact (tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z}) ∧
      tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z} ⊆ G := by
  have hsupport : tsupport (fderiv ℝ θ) ⊆ closedBall p r :=
    (tsupport_fderiv_subset ℝ).trans (hs.trans ball_subset_closedBall)
  have hlevel : IsClosed (closedBall p r ∩ q ⁻¹' Ici t) :=
    hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
  have heq : tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z} =
      tsupport (fderiv ℝ θ) ∩ (closedBall p r ∩ q ⁻¹' Ici t) := by
    ext z
    constructor
    · rintro ⟨hz, hqz⟩
      exact ⟨hz, hsupport hz, hqz⟩
    · rintro ⟨hz, _, hqz⟩
      exact ⟨hz, hqz⟩
  constructor
  · rw [heq]
    exact (hc.fderiv ℝ).inter_right hlevel
  · intro z hz
    exact h z (hsupport hz.1) (he z hz.1) hz.2

omit [InnerProductSpace ℂ E] in
/-- If q is continuous at p with 2t < q p, then q ≥ 2t on some closed ball about p of positive
radius less than the given a > 0. -/
theorem contact_level_ball (ha : 0 < a) (hq : ContinuousAt q p) (ht : 2 * t < q p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < a ∧ ∀ z ∈ closedBall p ρ, 2 * t ≤ q z := by
  have hn : ∀ᶠ z in 𝓝 p, 2 * t < q z := hq (Ioi_mem_nhds ht)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let ρ := min δ a / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρa : ρ < a := by dsimp [ρ]; linarith [min_le_right δ a]
  have hρδ : ρ < δ := by dsimp [ρ]; linarith [min_le_left δ a]
  refine ⟨ρ, hρ, hρa, ?_⟩
  intro z hz
  exact le_of_lt (hsub ((closedBall_subset_ball hρδ) hz))

end KahlerExtension
