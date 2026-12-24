module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Linarith

/-!
# Properness from complete locally compact length geometry

A compactness argument for Lemma 3.1 of the manuscript. An almost
minimizing path can be stopped at a prescribed distance from its starting
point. Only the quantitative consequence in the hypotheses below is needed.
-/

public section

open Set Metric Filter Topology

namespace KahlerExtension

variable {M : Type*} [MetricSpace M]

/-- Assume that for all points x, y, all 0 ≤ r ≤ dist x y and all ε > 0 there is z with dist x
z ≤ r and dist z y ≤ dist x y - r + ε. Then, for r ≥ 0, δ > 0 and R < r + δ, every point of the
closed R-ball is at distance less than δ from the closed r-ball with the same center. -/
theorem closedBall_subset_thickening
    (h : ∀ x y : M, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
      ∀ ε : ℝ, 0 < ε → ∃ z, dist x z ≤ r ∧ dist z y ≤ dist x y - r + ε)
    (x : M) {r R δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hR : R < r + δ) :
    closedBall x R ⊆ thickening δ (closedBall x r) := by
  intro y hy
  rw [mem_thickening_iff]
  by_cases hyR : dist x y ≤ r
  · exact ⟨y, by simpa [mem_closedBall, dist_comm] using hyR, by simpa using hδ⟩
  · obtain ⟨z, hz, hzy⟩ := h x y r hr (le_of_lt (lt_of_not_ge hyR)) ((r + δ - R) / 2) (by linarith)
    refine ⟨z, by simpa [mem_closedBall, dist_comm] using hz, ?_⟩
    have hy' : dist x y ≤ R := by simpa [mem_closedBall, dist_comm] using hy
    rw [dist_comm]
    linarith

/-- A complete, locally compact metric space with almost intermediate points at every prescribed
distance has compact closed balls. The hypothesis asks, for 0 ≤ r ≤ dist x y and ε > 0, for z
with dist x z ≤ r and dist z y ≤ dist x y - r + ε. -/
theorem properSpace_of_almost_between [LocallyCompactSpace M] [CompleteSpace M]
    (h : ∀ x y : M, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
      ∀ ε : ℝ, 0 < ε → ∃ z, dist x z ≤ r ∧ dist z y ≤ dist x y - r + ε) :
    ProperSpace M := by
  refine ⟨?_⟩
  intro x R
  let S : Set ℝ := {r | 0 ≤ r ∧ IsCompact (closedBall x r)}
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    simp
  have hunb : ¬ BddAbove S := by
    intro hb
    let A := sSup S
    have hA0 : 0 ≤ A := le_csSup hb h0
    have hAtb : TotallyBounded (closedBall x A) := by
      apply Metric.totallyBounded_iff.mpr
      intro ε hε
      have hlt : A - ε / 3 < sSup S := by dsimp [A]; linarith
      obtain ⟨r, hrS, hrA⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hlt
      obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hrS.2.totallyBounded (ε / 3) (by positivity)
      refine ⟨t, ht, ?_⟩
      intro y hy
      have hnear : y ∈ thickening (ε / 3) (closedBall x r) :=
        closedBall_subset_thickening h x hrS.1 (by positivity) (by linarith) hy
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hnear
      obtain ⟨q, hqt, hzq⟩ := mem_iUnion₂.mp (hcover hz)
      apply mem_iUnion₂.mpr
      refine ⟨q, hqt, ?_⟩
      have htri := dist_triangle y z q
      change dist y q < ε
      change dist z q < ε / 3 at hzq
      linarith
    have hAc : IsCompact (closedBall x A) := hAtb.isCompact_of_isClosed isClosed_closedBall
    obtain ⟨δ, hδ, hc⟩ := hAc.exists_isCompact_cthickening
    have hs : closedBall x (A + δ / 2) ⊆ cthickening δ (closedBall x A) :=
      (closedBall_subset_thickening h x hA0 hδ (by linarith)).trans (thickening_subset_cthickening _ _)
    have hm : A + δ / 2 ∈ S := ⟨by linarith, hc.of_isClosed_subset isClosed_closedBall hs⟩
    have := le_csSup hb hm
    dsimp [A] at *
    linarith
  have hex : ∃ r ∈ S, R ≤ r := by
    by_contra hn
    apply hunb
    refine ⟨R, ?_⟩
    intro r hr
    by_contra hR
    exact hn ⟨r, hr, le_of_lt (lt_of_not_ge hR)⟩
  obtain ⟨r, hr, hR⟩ := hex
  exact hr.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hR)

end KahlerExtension
