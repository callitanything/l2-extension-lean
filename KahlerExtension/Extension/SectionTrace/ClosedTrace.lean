module

public import KahlerExtension.Extension.SectionTrace.AnchorTrace
public import KahlerExtension.Extension.SectionTrace.ShiftSection
public import KahlerExtension.Extension.SectionTrace.SliceAnchor
public import KahlerExtension.Extension.FromMetric

/-!
# Finite slice mass from closedness

For Lemma 7.1 take a ball at any point reached by the open part
of the section. No potential is required on the ambient region.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : E → E →L[ℂ] E}
  {D G : Set E} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ}

/-- The mass bound in Lemma 7.1. If the extension of the form by zero is closed on `G`, with `A`
continuous and nonnegative on the open set `D`, then on every affine section the restricted form
has finite trace mass near each point of the section of `G` in the closure of the section of `D`.
No exceptional sections occur. -/
theorem IsClosedZeroExtension.section_trace (h : IsClosedZeroExtension μ D G A)
    (hD : IsOpen D) (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (ν : Measure S) [ν.IsAddHaarMeasure] (a : E) (L : S →ₗᵢ[ℂ] E)
    (b : OrthonormalBasis (Fin m) ℂ S) :
    HasLocalTraceMass ν (sectionMap a L ⁻¹' D) (sectionMap a L ⁻¹' G) b (sectionForm a L A) := by
  intro s hs
  obtain ⟨V₁, hV₁, hs₁, hi₁⟩ := h.1 (sectionMap a L s) hs.1
  obtain ⟨V₂, hV₂, hs₂, hc₂⟩ := h.2 (sectionMap a L s) hs.1
  let U := V₁ ∩ V₂
  have hU : IsOpen U := hV₁.inter hV₂
  have hsU : sectionMap a L s ∈ U := ⟨hs₁, hs₂⟩
  have hi (v w : E) : IntegrableOn (fun z => realTwoForm (A z) v w) (U ∩ D) μ :=
    (hi₁ v w).mono_set (inter_subset_inter_left D inter_subset_left)
  have hclosed : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ v w t, exteriorTest μ D A f v w t = 0 := by
    intro f hf hfc hfs
    exact hc₂ f hf hfc (hfs.trans inter_subset_right)
  obtain ⟨y, R, r, hr, hrR, hsy, hyU, hyD⟩ :=
    section_anchor hU hD a L hsU hs.2
  have hh := anchor_trace (μ := μ) hD hU hA hp hi hclosed hr hrR hyU hyD ν L b
  refine ⟨ball s R, isOpen_ball, mem_ball_self (lt_of_lt_of_le hr hrR), ?_⟩
  exact shift_section_mass ν hD a L b hsy hh

end KahlerExtension
