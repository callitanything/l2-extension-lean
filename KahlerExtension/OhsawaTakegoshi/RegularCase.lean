module

public import KahlerExtension.Foundations.Pseudoconvex.RegularSublevel
public import KahlerExtension.OhsawaTakegoshi.BoundedBelow

/-!
# The regular hyperplane case

A restriction of Lemma 2.3 to regular strictly pseudoconvex sublevels,
smooth strictly plurisubharmonic weights and data holomorphic near
the entire closed section. Connectedness of the section is unrestricted.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

universe u

/-- One constant for all dimensions under the indicated diameter bound.
The set W contains even points of the plane which only touch the closure. -/
def HasRegularHyperplaneExtension (d : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
    finrank ℂ S + 1 = finrank ℂ E →
    ∀ D : Set E, IsRegularStrictSublevel D → diam D ≤ d →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (u : E → ℝ), ContDiff ℝ ∞ u →
      (∀ z ∈ closure D, ∀ w : E, w ≠ 0 → 0 < leviValue u z w) →
    ∀ W : Set S, IsOpen W → sectionMap a L ⁻¹' closure D ⊆ W →
    ∀ f : S → ℂ, DifferentiableOn ℂ f W →
      weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
        (fun z => (u (sectionMap a L z) : EReal)) < ⊤ →
      ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ sectionMap a L) f (sectionMap a L ⁻¹' D) ∧
        weightedIntegral (complexVolume E) D F (fun z => (u z : EReal)) ≤
          (C : ℝ≥0∞) * weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
            (fun z => (u (sectionMap a L z) : EReal))

end KahlerExtension
