module

public import KahlerExtension.Extension.SectionTrace.MassTotal

/-!
# Sum of masses over translations

The bound for Lemma 7.1 uses a total integral that does not
depend on the smoothing radius.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [MeasurableSpace S]
  [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {m : ℕ} {θ : S → ℝ}

/-- Let θ ≥ 0 be C² with compact support, and let the functions u_j ≥ 0 be C² and integrable. The
sum over j of their translated masses is a nonnegative integrable C² function on the ambient
space, whose integral is the sum over j of the products of the integrals of θ and u_j. -/
theorem massSum_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (u : Fin m → E → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hu0 : ∀ j z, 0 ≤ u j z) (hi : ∀ j, Integrable (u j) μ) :
    let F := (fun y => ∑ j, translatedMass ν L θ (u j) y)
    ContDiff ℝ 2 F ∧ (∀ z, 0 ≤ F z) ∧ Integrable F μ ∧
      (∫ z, F z ∂μ) = ∑ j, (∫ z, θ z ∂ν) * ∫ y, u j y ∂μ := by
  let f : Fin m → E → ℝ := fun j => translatedMass ν L θ (u j)
  have hθi : Integrable θ ν := hθ.continuous.integrable_of_hasCompactSupport hc
  have hfi (j : Fin m) : Integrable (f j) μ :=
    (translatedMass_integral L hθ.continuous hθi (hu j).continuous (hi j)).1
  have hfe (j : Fin m) : (∫ y, f j y ∂μ) = (∫ z, θ z ∂ν) * ∫ y, u j y ∂μ :=
    (translatedMass_integral L hθ.continuous hθi (hu j).continuous (hi j)).2
  change ContDiff ℝ 2 (fun y => ∑ j, f j y) ∧ (∀ z, 0 ≤ ∑ j, f j z) ∧
    Integrable (fun y => ∑ j, f j y) μ ∧
      (∫ y, ∑ j, f j y ∂μ) = ∑ j, (∫ z, θ z ∂ν) * ∫ y, u j y ∂μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum (fun j _ => translatedMass_contDiff_two L hθ hc (hu j))
  · intro z
    apply Finset.sum_nonneg
    intro j hj
    apply integral_nonneg
    intro w
    exact mul_nonneg (hθ0 w) (hu0 j _)
  · exact integrable_finsetSum _ (fun j _ => hfi j)
  · rw [integral_finsetSum _ (fun j _ => hfi j)]
    exact Finset.sum_congr rfl (fun j _ => hfe j)

end KahlerExtension
