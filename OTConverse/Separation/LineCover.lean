module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniformly small covers of line sections

Lemma 7.2 of the converse theorem. The number of discs is kept fixed
when one passes to a sufficiently thin neighborhood.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Each line section can be covered by at most m open discs of the
given radius, with centers on the section. -/
def HasLineCovers (A : Set E) (m : ℕ) (r : ℝ) : Prop :=
  ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), ∃ s : Finset ℂ, s.card ≤ m ∧
    (∀ t ∈ s, sectionMap a L t ∈ A) ∧
    ∀ t : ℂ, sectionMap a L t ∈ A → ∃ c ∈ s, dist t c < r

/-- At most m points occur in each complex line section. -/
def HasFiniteSections (A : Set E) (m : ℕ) : Prop :=
  ∀ x v : E, v ≠ 0 → ∃ s : Finset ℂ, s.card ≤ m ∧ ∀ t : ℂ, x + t • v ∈ A → t ∈ s

private theorem recenter_cover {T : Set ℂ} {s : Finset ℂ} {r : ℝ}
    (h : ∀ z ∈ T, ∃ c ∈ s, dist z c < r / 2) :
    ∃ u : Finset ℂ, u.card ≤ s.card ∧ (∀ c ∈ u, c ∈ T) ∧
      ∀ z ∈ T, ∃ c ∈ u, dist z c < r := by
  classical
  let P (c : ℂ) := ∃ z ∈ T, dist z c < r / 2
  have hw (c : ℂ) : ∃ z : ℂ, P c → z ∈ T ∧ dist z c < r / 2 := by
    by_cases hc : P c
    · obtain ⟨z, hz⟩ := hc
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => (hc h').elim⟩
  choose w hw using hw
  refine ⟨(s.filter P).image w, Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    exact (hw b (Finset.mem_filter.mp hb).2).1
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := h z hz
    have hp : P c := ⟨z, hz, hzc⟩
    refine ⟨w c, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hp⟩), ?_⟩
    linarith [(hw c hp).2, dist_triangle_right z (w c) c]

/-- When restricting a cover to a subset, the centers may be chosen
in the subset at the expense of doubling the radius. -/
theorem HasLineCovers.mono {A B : Set E} {m : ℕ} {r : ℝ}
    (h : HasLineCovers B m (r / 2)) (hs : A ⊆ B) : HasLineCovers A m r := by
  intro a L
  obtain ⟨s, hc, _, hh⟩ := h a L
  obtain ⟨u, hu, hw⟩ := recenter_cover (T := sectionMap a L ⁻¹' A) (s := s) (r := r)
    (fun t ht => hh t (hs ht))
  exact ⟨u, hu.trans hc, hw⟩

/-- Covers by arbitrarily centered discs give section-centered covers
of twice the radius. -/
theorem HasLineCovers.of_cover {A : Set E} {m : ℕ} {r : ℝ}
    (h : ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), ∃ s : Finset ℂ, s.card ≤ m ∧
      ∀ t : ℂ, sectionMap a L t ∈ A → ∃ c ∈ s, dist t c < r / 2) :
    HasLineCovers A m r := by
  intro a L
  obtain ⟨s, hc, hh⟩ := h a L
  obtain ⟨u, hu, hw⟩ := recenter_cover (T := sectionMap a L ⁻¹' A) (s := s) (r := r) hh
  exact ⟨u, hu.trans hc, hw⟩

end OTConverse
