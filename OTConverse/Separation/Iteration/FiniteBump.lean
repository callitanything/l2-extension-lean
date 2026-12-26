module

public import OTConverse.Separation.Iteration.Cluster

/-!
# Finite sums of scaled bumps

At a point outside the new exceptional neighborhood, each summand has nonnegative Levi form.
If the point also lies in a central ball, one summand supplies the positive lower bound.
-/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped BigOperators Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- The sum of normalized copies of a one-scale bump at a finite set of centers. -/
def clusterBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) (r : ℝ) (b : E → ℝ) (x : E) : ℝ :=
  ∑ y ∈ Y, scaledBump r y b x

/-- A finite sum of normalized bumps is smooth and nonnegative. -/
theorem clusterBump_smooth_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) (r : ℝ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ z, 0 ≤ b z) :
    ContDiff ℝ ∞ (clusterBump Y r b) ∧ ∀ x, 0 ≤ clusterBump Y r b x := by
  constructor
  · exact ContDiff.sum (fun y _ => scaledBump_smooth r y hb)
  · intro x
    exact Finset.sum_nonneg (fun y _ => scaledBump_nonneg r y x hb0)

/-- A finite sum of compactly supported normalized bumps is compactly supported. -/
theorem clusterBump_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (Y : Finset E) {r : ℝ} (hr : 0 < r) {b : E → ℝ}
    (hb : ∀ z, 3 / 2 ≤ ‖z‖ → b z = 0) : HasCompactSupport (clusterBump Y r b) := by
  have h := HasCompactSupport.finset_sum (s := Y) (f := fun y => scaledBump r y b)
    (fun y _ => scaledBump_compact hr y hb)
  have he : clusterBump Y r b = ∑ y ∈ Y, scaledBump r y b := by
    funext x
    simp [clusterBump, Finset.sum_apply]
  rw [he]
  exact h

/-- The cluster bump vanishes at points outside all of its support balls. -/
theorem clusterBump_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) {r : ℝ} (hr : 0 < r) {b : E → ℝ}
    (hb : ∀ z, 3 / 2 ≤ ‖z‖ → b z = 0) (x : E)
    (hx : ∀ y ∈ Y, 3 / 2 * r ≤ dist x y) : clusterBump Y r b x = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  apply scaledBump_zero hr y x hb
  simpa [dist_eq_norm] using hx y hy

/-- Away from the scaled exceptional cluster every summand has nonnegative Levi form. -/
theorem clusterBump_each_levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) {r ε : ℝ} (hr : 0 < r) {X : Set E} {b : E → ℝ}
    (hb : ContDiff ℝ 2 b)
    (hlev : ∀ z, (∀ w ∈ X, ε ≤ dist z w) → ∀ v, 0 ≤ leviValue b z v)
    (x v : E) (hx : x ∉ cthickening (r * ε) (scaledCluster Y r X)) :
    ∀ y ∈ Y, 0 ≤ leviValue (scaledBump r y b) x v := by
  intro y hy
  apply scaledBump_away hr y x v hb hlev
  intro w hw
  have hmem : y + (r : ℂ) • w ∈ scaledCluster Y r X := by
    simp only [scaledCluster, mem_iUnion, exists_prop]
    exact ⟨y, hy, w, hw, rfl⟩
  by_contra hnot
  have hd : dist x (y + (r : ℂ) • w) ≤ r * ε := (lt_of_not_ge hnot).le
  exact hx (mem_cthickening_of_dist_le x _ _ _ hmem hd)

/-- The cluster bump has nonnegative Levi form outside the exceptional neighborhood. -/
theorem clusterBump_away {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) {r ε : ℝ} (hr : 0 < r) {X : Set E} {b : E → ℝ}
    (hb : ContDiff ℝ 2 b)
    (hlev : ∀ z, (∀ w ∈ X, ε ≤ dist z w) → ∀ v, 0 ≤ leviValue b z v)
    (x v : E) (hx : x ∉ cthickening (r * ε) (scaledCluster Y r X)) :
    0 ≤ leviValue (clusterBump Y r b) x v := by
  change 0 ≤ leviValue (fun z => ∑ y ∈ Y, scaledBump r y b z) x v
  rw [leviValue_finset_sum Y (fun y => scaledBump r y b)
    (fun y _ => scaledBump_smooth r y hb) x v]
  exact Finset.sum_nonneg (clusterBump_each_levi Y hr hb hlev x v hx)

/-- At a point in a central ball and outside the exceptional neighborhood, the entire
cluster bump has a unit Levi lower bound. -/
theorem clusterBump_central {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Finset E) {r ε κ : ℝ} (hr : 0 < r) {X : Set E} {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b)
    (hlev : ∀ z, (∀ w ∈ X, ε ≤ dist z w) → ∀ v, 0 ≤ leviValue b z v)
    (hcenter : ∀ z, ‖z‖ ≤ κ → ∀ v, ‖v‖ ^ 2 ≤ leviValue b z v)
    (x v : E) (hx : x ∉ cthickening (r * ε) (scaledCluster Y r X))
    (y : E) (hy : y ∈ Y) (hxy : dist x y ≤ κ * r) :
    ‖v‖ ^ 2 ≤ leviValue (clusterBump Y r b) x v := by
  change ‖v‖ ^ 2 ≤ leviValue (fun z => ∑ y ∈ Y, scaledBump r y b z) x v
  rw [leviValue_finset_sum Y (fun y => scaledBump r y b)
    (fun y _ => (scaledBump_smooth r y hb).of_le (by simp)) x v]
  have hnon := clusterBump_each_levi Y hr (hb.of_le (by simp)) hlev x v hx
  have hsingle := Finset.single_le_sum hnon hy
  have hcentral := scaledBump_central hr y x v (hb.of_le (by simp)) hcenter (by simpa [dist_eq_norm] using hxy)
  exact hcentral.trans hsingle

end OTConverse
