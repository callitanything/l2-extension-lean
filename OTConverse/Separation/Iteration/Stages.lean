module

public import OTConverse.Separation.Iteration.Cluster

/-!
# The geometry of the iterative construction

`CoverStage.Step` records how one generation covers the preceding exceptional region while
allowing thinner neighborhoods. Choosing a new radius after counting the centers lets the
scale depend on the size of the line cover.
-/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped BigOperators Classical

namespace OTConverse

/-- Data at one stage, including its prescribed cover of a compact neighborhood. -/
structure CoverStage (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : Set E) (m : ℕ) (δ : ℕ → ℕ → ℝ) (j : ℕ) where
  /-- Translation centers of the copies of the model set. -/
  centers : Finset E
  /-- Dilation factor for these copies. -/
  scale : ℝ
  /-- Thickness of the closed neighborhood of the cluster. -/
  radius : ℝ
  /-- The copies have positive scale. -/
  scale_pos : 0 < scale
  /-- The closed neighborhood contains an open neighborhood. -/
  radius_pos : 0 < radius
  /-- The thickness is small compared with the scale. -/
  radius_le : radius ≤ scale / 10
  /-- Each line section is covered with the prescribed count and radius. -/
  covers : HasLineCovers (cthickening radius (scaledCluster centers scale X))
    (centers.card * m + 1) (δ j (centers.card * m + 1) / 2)

/-- The compact cluster at a stage. -/
def CoverStage.cluster {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {j : ℕ} (s : CoverStage E X m δ j) : Set E :=
  scaledCluster s.centers s.scale X

/-- The closed neighborhood assigned to a stage. -/
def CoverStage.closedNeighborhood {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {j : ℕ} (s : CoverStage E X m δ j) : Set E :=
  cthickening s.radius s.cluster

/-- The number of discs assigned to a stage. -/
def CoverStage.count {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {j : ℕ} (s : CoverStage E X m δ j) : ℕ :=
  s.centers.card * m + 1

/-- A finite-section bound may be increased. -/
theorem finiteSections_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Set E} {m k : ℕ} (h : HasFiniteSections A m) (hm : m ≤ k) : HasFiniteSections A k := by
  intro x v hv
  obtain ⟨s, hs, ht⟩ := h x v hv
  exact ⟨s, hs.trans hm, ht⟩

/-- A radius satisfying the line-cover constraint can be chosen for any finite cluster. -/
theorem exists_stage_radius {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} (hX : IsCompact X)
    (hsec : HasFiniteSections X m) (hδ : ∀ j k, 0 < δ j k)
    (hcover : ∀ {Z : Set E} {k : ℕ}, IsCompact Z → HasFiniteSections Z k →
      ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ η → HasLineCovers (cthickening t Z) k r)
    (j : ℕ) (Y : Finset E) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r / 10 ∧
      HasLineCovers (cthickening t (scaledCluster Y r X))
        (Y.card * m + 1) (δ j (Y.card * m + 1) / 2) := by
  have hc := scaledCluster_compact Y r hX
  have hs := finiteSections_mono (scaledCluster_finite_sections Y hr hsec)
    (Nat.le_add_right _ 1)
  obtain ⟨η, hη, hηcover⟩ := hcover hc hs (δ j (Y.card * m + 1) / 2) (by
    have := hδ j (Y.card * m + 1)
    positivity)
  let t := min (η / 2) (r / 10)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t, ht, min_le_right _ _, hηcover t ht.le ?_⟩
  exact (min_le_left _ _).trans (by linarith)

/-- Relation between successive stages: the scale shrinks, the new centers lie in the
previous cluster, and their central balls cover that cluster. -/
def CoverStage.Step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {j : ℕ} (κ : ℝ)
    (s : CoverStage E X m δ j) (t : CoverStage E X m δ (j + 1)) : Prop :=
  t.scale ≤ s.scale / 10 ∧ t.scale ≤ s.radius / 10 ∧
  (∀ y ∈ t.centers, y ∈ s.cluster) ∧
  ∀ x ∈ s.cluster, ∃ y ∈ t.centers, dist x y < κ * t.scale / 4

/-- Every stage has a successor with a sufficiently small scale and a finite net of centers. -/
theorem CoverStage.exists_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} (hX : IsCompact X)
    (hsec : HasFiniteSections X m) (hδ : ∀ j k, 0 < δ j k)
    (hcover : ∀ {Z : Set E} {k : ℕ}, IsCompact Z → HasFiniteSections Z k →
      ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ η → HasLineCovers (cthickening t Z) k r)
    {κ : ℝ} (hκ : 0 < κ) {j : ℕ} (s : CoverStage E X m δ j) :
    ∃ t : CoverStage E X m δ (j + 1), s.Step κ t := by
  let r := min (s.scale / 10) (s.radius / 10)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith [s.scale_pos]) (by linarith [s.radius_pos])
  have hcluster : IsCompact s.cluster := scaledCluster_compact s.centers s.scale hX
  obtain ⟨Y, hYsub, hYcover⟩ := compact_finite_net hcluster (show 0 < κ * r / 4 by positivity)
  obtain ⟨t, ht, htr, htc⟩ := exists_stage_radius hX hsec hδ hcover (j + 1) Y hr
  let next : CoverStage E X m δ (j + 1) := ⟨Y, r, t, hr, ht, htr, htc⟩
  refine ⟨next, ?_⟩
  exact ⟨min_le_left _ _, min_le_right _ _, hYsub, hYcover⟩

/-- There is a sequence of stages beginning with the original set and satisfying the
successor relation. -/
theorem exists_stage_chain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} (hX : IsCompact X)
    (hsec : HasFiniteSections X m) (hδ : ∀ j k, 0 < δ j k)
    (hcover : ∀ {Z : Set E} {k : ℕ}, IsCompact Z → HasFiniteSections Z k →
      ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ η → HasLineCovers (cthickening t Z) k r)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ stages : ∀ j, CoverStage E X m δ j,
      (stages 0).centers = {0} ∧ (stages 0).scale = 1 ∧
        ∀ j, (stages j).Step κ (stages (j + 1)) := by
  have hbase := exists_stage_radius hX hsec hδ hcover 0 ({0} : Finset E) (show (0 : ℝ) < 1 by norm_num)
  let r0 := Classical.choose hbase
  have hr0 := Classical.choose_spec hbase
  let initial : CoverStage E X m δ 0 := ⟨{0}, 1, r0, by norm_num, hr0.1, hr0.2.1, hr0.2.2⟩
  let next : ∀ j, CoverStage E X m δ j → CoverStage E X m δ (j + 1) :=
    fun _ s => Classical.choose (CoverStage.exists_step hX hsec hδ hcover hκ s)
  let stages : ∀ j, CoverStage E X m δ j := fun j => Nat.rec initial next j
  refine ⟨stages, rfl, rfl, ?_⟩
  intro j
  exact Classical.choose_spec (CoverStage.exists_step hX hsec hδ hcover hκ (stages j))

end OTConverse
