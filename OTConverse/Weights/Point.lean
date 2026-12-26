module

public import OTConverse.Basic.Constant
public import KahlerExtension.Foundations.Pseudoconvex.Line

/-!
# Point estimates for one weight

The zero subspace carries unit mass. In the plane one may use the
hyperplane theorem directly on the entire bounded open section,
even when the section is disconnected. This yields a uniform constant
for the argument in Theorem 4.1 of the converse theorem.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Module KahlerExtension
open scoped ENNReal NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {φ : E → EReal} {C : ℝ≥0} {p : E}

/-- Every holomorphic function of finite weighted square integral on `D`
continues holomorphically to `G`. There is no bound on the continuation.
This is useful on planar sections, where only these functions may extend. -/
def ExtendsWeightedL2 (D G : Set E) (φ : E → EReal) : Prop :=
  ∀ f : E → ℂ, DifferentiableOn ℂ f D → weightedIntegral (complexVolume E) D f φ < ∞ →
    ∃ F : E → ℂ, DifferentiableOn ℂ F G ∧ EqOn F f D

/-- The extension estimate for value one at a particular point. -/
def PointEstimateAt (D : Set E) (φ : E → EReal) (p : E) (C : ℝ≥0) : Prop :=
  ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ F p = 1 ∧
    weightedIntegral (complexVolume E) D F φ ≤ (C : ℝ≥0∞) * EReal.exp (-φ p)

/-- The point condition of Theorem 4.1. Its constant may depend on the
weight and the domain, and is uniform over the points of finite weight. -/
def HasPointEstimate (D : Set E) (φ : E → EReal) : Prop :=
  ∃ C : ℝ≥0, ∀ p ∈ D, φ p ≠ ⊥ → PointEstimateAt D φ p C

/-- The exponential factor in a point estimate is finite away from poles. -/
theorem point_weight_lt_top {t : EReal} (ht : t ≠ ⊥) : EReal.exp (-t) < ∞ := by
  rw [EReal.exp_neg]
  exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (mt EReal.exp_eq_zero_iff.mp ht))

/-- Evaluation of the point-section estimate using the unit mass convention. -/
theorem pointEstimateAt_of_section (h : HasExtensionEstimate (complexVolume E)
    (complexVolume ↥(⊥ : Submodule ℂ E)) D (sectionMap p (⊥ : Submodule ℂ E).subtypeₗᵢ) φ C)
    (hp : p ∈ D) (hf : φ p ≠ ⊥) : PointEstimateAt D φ p C := by
  let S := (⊥ : Submodule ℂ E)
  let i := sectionMap p S.subtypeₗᵢ
  have he : i = fun _ => p := by
    funext z
    rw [Subsingleton.elim z 0]
    simp [i, sectionMap]
  have hi : i ⁻¹' D = univ := he ▸ preimage_const_of_mem hp
  have hw : weightedIntegral (complexVolume ↥S) (i ⁻¹' D) (fun _ => 1) (φ ∘ i) =
      EReal.exp (-φ p) := by
    rw [hi, he]
    simp [weightedIntegral, weightedDensity, complexVolume_point]
  have hfin := hw.trans_lt (point_weight_lt_top hf)
  obtain ⟨F, hF, hFp, hbound⟩ := h _ (differentiableOn_const _) hfin
  refine ⟨F, hF, ?_, hbound.trans_eq (congrArg (fun a => (C : ℝ≥0∞) * a) hw)⟩
  have hz : (0 : S) ∈ i ⁻¹' D := hi.symm ▸ mem_univ _
  simpa [Function.comp, sectionMap] using hFp hz

/-- The point case of the estimate on all affine sections. -/
theorem HasOTAt.points {cost : ℕ → ℝ → ℝ≥0} (h : HasOTAt cost D φ)
    (hd : 0 < finrank ℂ E) : HasPointEstimate D φ := by
  refine ⟨cost (finrank ℂ E) (diam D), ?_⟩
  intro x hx hf
  refine pointEstimateAt_of_section (h _ hd ?_ x (⊥ : Submodule ℂ E).subtypeₗᵢ ?_) hx hf
  · simp
  · exact ⟨0, by simpa [sectionMap] using hx⟩

/-- A uniform estimate at the origin of any bounded open subset of
the plane containing the origin and having diameter at most d. -/
theorem planar_point_estimate {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {d : ℝ} (hd : diam U ≤ d) {w : ℂ → EReal} (hw : IsPSHOn w U)
    (h0 : (0 : ℂ) ∈ U) (hf : w 0 ≠ ⊥) : PointEstimateAt U w 0 (otConstant 1 d) := by
  let r := max 1 d.toNNReal
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdr : d ≤ (r : ℝ) :=
    (Real.le_coe_toNNReal d).trans (by exact_mod_cast le_max_right (1 : ℝ≥0) d.toNNReal)
  have hh : HasHyperplaneExtension.{0} d (r ^ 2 * regularHyperplaneConstant) :=
    HasHyperplaneExtension.dilate
      (HasRegularHyperplaneExtension.all_open hasRegularHyperplaneExtension_one.{0}) hr hdr
  have hp := isPseudoconvex_of_finrank_one hU hb (finrank_self ℂ)
  apply pointEstimateAt_of_section _ h0 hf
  simp only [otConstant, pow_one]
  exact hh (by simp) U hp hb hd 0 (⊥ : Submodule ℂ ℂ).subtypeₗᵢ w hw

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normalized holomorphic datum on the section through p has
a square-integral bound depending only on the diameter of the ambient set. -/
theorem line_point_estimate (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hw : IsPSHOn φ D) (hp : p ∈ D) (hf : φ p ≠ ⊥) (L : ℂ →ₗᵢ[ℂ] E) :
    PointEstimateAt (sectionMap p L ⁻¹' D) (φ ∘ sectionMap p L) 0 (otConstant 1 (diam D)) := by
  have hi := sectionMap_isometry p L
  refine planar_point_estimate (hD.preimage hi.continuous)
    (hi.antilipschitzWith.isBounded_preimage hb) ?_ (hw.affine p L.toContinuousLinearMap) ?_ ?_
  · rw [← hi.diam_image]
    exact diam_mono (image_preimage_subset _ _) hb
  · simpa [sectionMap] using hp
  · simpa [sectionMap] using hf

end OTConverse
