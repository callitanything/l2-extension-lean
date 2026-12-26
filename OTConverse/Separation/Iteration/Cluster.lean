module

public import OTConverse.Separation.Iteration.ScaledBump
public import OTConverse.Separation.LineCover

/-!
# Finite clusters of scaled compact sets

A finite net gives the centers of the next generation of scaled copies. The product of the
number of centers and the old line-section bound controls the number of intersection points
for the new cluster.
-/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped BigOperators Classical

namespace OTConverse

/-- The union of the copies of a set of centers with a common positive scale. -/
def scaledCluster {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) (r : ℝ) (X : Set E) : Set E :=
  ⋃ y ∈ Y, (fun w => y + (r : ℂ) • w) '' X

/-- Finite clusters of a compact set are compact. -/
theorem scaledCluster_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) (r : ℝ) {X : Set E} (hX : IsCompact X) : IsCompact (scaledCluster Y r X) := by
  apply Finset.isCompact_biUnion
  intro y _
  exact hX.image (continuous_const.add (continuous_const.smul continuous_id))

/-- A finite cluster has a uniform line-section bound equal to the number of centers
times the bound for the original set. -/
theorem scaledCluster_finite_sections {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : Finset E) {r : ℝ} (hr : 0 < r) {X : Set E} {m : ℕ}
    (hX : HasFiniteSections X m) : HasFiniteSections (scaledCluster Y r X) (Y.card * m) := by
  intro x v hv
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hv' : ((r : ℂ)⁻¹) • v ≠ 0 := smul_ne_zero (inv_ne_zero hrC) hv
  have hs (y : E) : ∃ s : Finset ℂ, s.card ≤ m ∧
      ∀ t, x + t • v ∈ (fun w => y + (r : ℂ) • w) '' X → t ∈ s := by
    obtain ⟨s, hs, hm⟩ := hX (((r : ℂ)⁻¹) • (x - y)) (((r : ℂ)⁻¹) • v) hv'
    refine ⟨s, hs, ?_⟩
    intro t ⟨w, hw, he⟩
    apply hm t
    have harg : ((r : ℂ)⁻¹) • (x - y) + t • (((r : ℂ)⁻¹) • v) = w := by
      have hxy : x + t • v - y = (r : ℂ) • w := by rw [← he]; simp
      have hnorm := congrArg (fun z : E => ((r : ℂ)⁻¹) • z) hxy
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hrC, one_smul] at hnorm
      have heleft : ((r : ℂ)⁻¹) • (x - y) + t • (((r : ℂ)⁻¹) • v) =
          ((r : ℂ)⁻¹) • x + (((r : ℂ)⁻¹) * t) • v - ((r : ℂ)⁻¹) • y := by
        rw [smul_sub, smul_smul, mul_comm t ((r : ℂ)⁻¹)]
        abel
      rw [heleft]
      exact hnorm
    rwa [harg]
  let S : E → Finset ℂ := fun y => Classical.choose (hs y)
  have hspec (y : E) := Classical.choose_spec (hs y)
  refine ⟨Y.biUnion S, ?_, ?_⟩
  · calc
      (Y.biUnion S).card ≤ ∑ y ∈ Y, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y, m := Finset.sum_le_sum (fun y _ => (hspec y).1)
      _ = Y.card * m := by simp
  · intro t ht
    simp only [scaledCluster, mem_iUnion, exists_prop] at ht
    obtain ⟨y, hy, ht⟩ := ht
    exact Finset.mem_biUnion.mpr ⟨y, hy, (hspec y).2 t ht⟩

/-- A compact set has a finite net with all centers in the set. -/
theorem compact_finite_net {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hX : IsCompact X) {d : ℝ} (hd : 0 < d) :
    ∃ Y : Finset E, (∀ y ∈ Y, y ∈ X) ∧
      ∀ x ∈ X, ∃ y ∈ Y, dist x y < d := by
  obtain ⟨T, hTX, hT, hcover⟩ := hX.finite_cover_balls hd
  refine ⟨hT.toFinset, ?_, ?_⟩
  · intro y hy
    exact hTX (hT.mem_toFinset.mp hy)
  · intro x hx
    have hh := hcover hx
    simp only [mem_iUnion, mem_ball] at hh
    obtain ⟨y, hy, hdist⟩ := hh
    exact ⟨y, hT.mem_toFinset.mpr hy, hdist⟩

/-- A cluster of copies of a subset of the unit ball lies in the scale-neighborhood
of any set containing its centers. -/
theorem scaledCluster_neighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) {r : ℝ} (hr : 0 ≤ r) {X A : Set E}
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1) (hY : ∀ y ∈ Y, y ∈ A) :
    scaledCluster Y r X ⊆ cthickening r A := by
  intro z hz
  simp only [scaledCluster, mem_iUnion, exists_prop] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := hz
  apply mem_cthickening_of_dist_le _ y r A (hY y hy)
  have hw' := hX w hw
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]
  nlinarith [norm_nonneg w]

end OTConverse
