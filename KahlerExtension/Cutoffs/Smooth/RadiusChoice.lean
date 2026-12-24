module

public import KahlerExtension.Cutoffs.Smooth.Ratio

/-!
# A common smoothing radius

Choose one small radius for the entire compact support in Lemma 3.1(a).
The ball for the directional estimate is twice the smoothing radius.
The plateau is prescribed on the smaller sublevel.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : E → E →L[ℂ] E} {D : Set E} {ρ : E → ℝ} {R : ℝ}

/-- For a continuous positive definite form and a continuous function ρ with compact sublevels on
the open set D, and for R > 0, there is one radius r > 0 with two properties. The r-balls about
points of D with ρ ≤ R / 2 stay in the part of D where ρ ≤ R. For x within 2r of a point of D
with ρ ≤ 2R, the 2r-ball about x lies in D, and the form at each of its points is at most 4 times
the form at x. -/
theorem exists_smoothing_radius (hD : IsOpen D) (hR : 0 < R)
    (hρ : ContinuousOn ρ D) (hc : ∀ s, 0 < s → IsCompact (D ∩ {z | ρ z ≤ s}))
    (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ D ∩ {z | ρ z ≤ R / 2}, ball x r ⊆ D ∩ {z | ρ z ≤ R}) ∧
      (∀ p ∈ D ∩ {z | ρ z ≤ 2 * R}, ∀ x ∈ ball p (2 * r),
        ball x (2 * r) ⊆ D ∧
        ∀ y ∈ ball x (2 * r), ∀ v, formValue (A y) v ≤ 4 * formValue (A x) v) := by
  let K₁ := D ∩ {z | ρ z ≤ R / 2}
  let K₂ := D ∩ {z | ρ z ≤ 2 * R}
  let O := D ∩ ρ ⁻¹' Iio R
  have hK₁ : IsCompact K₁ := hc (R / 2) (by positivity)
  have hK₂ : IsCompact K₂ := hc (2 * R) (by positivity)
  have hO : IsOpen O := hρ.isOpen_inter_preimage hD isOpen_Iio
  have hKO : K₁ ⊆ O := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change ρ x < R
    have hh : ρ x ≤ R / 2 := hx.2
    linarith
  obtain ⟨ε, hε, hεO⟩ := hK₁.exists_thickening_subset_open hO hKO
  obtain ⟨δ, hδ, hδform⟩ := exists_uniform_form_bound hD hK₂ inter_subset_left hA hp
  let r := min ε δ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by dsimp [r]; linarith [min_le_left ε δ]
  have hrδ : 4 * r < δ := by dsimp [r]; linarith [min_le_right ε δ]
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx y hy
    have hyO := hεO (mem_thickening_iff.mpr ⟨x, hx, lt_trans hy hrε⟩)
    exact ⟨hyO.1, le_of_lt hyO.2⟩
  · intro p hp x hx
    have hxδ : x ∈ ball p δ := by
      change dist x p < δ
      linarith [show dist x p < 2 * r from hx]
    have hbound : ∀ y ∈ ball x (2 * r), y ∈ ball p δ := by
      intro y hy
      change dist y p < δ
      have ht := dist_triangle y x p
      have hy' : dist y x < 2 * r := hy
      have hx' : dist x p < 2 * r := hx
      linarith
    refine ⟨?_, ?_⟩
    · intro y hy
      exact (hδform p hp y (hbound y hy) x hxδ).1
    · intro y hy v
      exact (hδform p hp y (hbound y hy) x hxδ).2.2 v

end KahlerExtension
