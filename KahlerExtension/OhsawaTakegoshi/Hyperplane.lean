module

public import KahlerExtension.OhsawaTakegoshi.Flag
public import KahlerExtension.OhsawaTakegoshi.Union
public import KahlerExtension.Foundations.Pseudoconvex.Connected

/-!
# Uniform estimates on connected domains suffice

Intermediate slices in the proof of Lemma 2.3 need not be connected.
Apply the same estimate to every component. The fixed common upper
bound on the diameter is retained when passing to a component.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Module
open scoped NNReal ENNReal

namespace KahlerExtension

universe u

/-- Hyperplane estimate on connected pseudoconvex domains. -/
def HasConnectedHyperplaneExtension (d : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
    finrank ℂ S + 1 = finrank ℂ E →
    ∀ D : Set E, IsPseudoconvex D → IsConnected D → Bornology.IsBounded D → diam D ≤ d →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal), IsPSHOn φ D →
      HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ C

/-- The hyperplane estimate on connected bounded pseudoconvex sets of diameter at most d implies
the estimate on all bounded pseudoconvex sets of diameter at most d, with the same constant. -/
theorem HasConnectedHyperplaneExtension.all_open {d : ℝ} {C : ℝ≥0}
    (h : HasConnectedHyperplaneExtension.{u} d C) : HasHyperplaneExtension.{u} d C := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hb hdiam a L φ hφ
  apply HasExtensionEstimate.of_components hD.isOpen (sectionMap_isometry a L).continuous
  intro x hx
  have hsub : connectedComponentIn D x ⊆ D := connectedComponentIn_subset D x
  exact h hdim (connectedComponentIn D x) (hD.component x)
    (isConnected_connectedComponentIn_iff.mpr hx) (hb.subset hsub)
    ((Metric.diam_mono hsub hb).trans hdiam) a L φ (hφ.mono hsub)

/-- Suppose that C d ≥ 1 and that the hyperplane estimate on connected domains holds with
constant C d at diameter at most d, for every d ≥ 0. Then the estimate of Lemma 2.3 holds in
every codimension k ≥ 1 with constant (C (diam D))^k. -/
theorem IsOhsawaTakegoshiBound.of_connectedHyperplane (C : ℝ → ℝ≥0) (hc : ∀ d, 0 ≤ d → 1 ≤ C d)
    (h : ∀ d, 0 ≤ d → HasConnectedHyperplaneExtension.{u} d (C d)) :
    IsOhsawaTakegoshiBound.{u} (fun k d => C d ^ k) := by
  exact IsOhsawaTakegoshiBound.of_hyperplane C hc
    (fun d hd => HasConnectedHyperplaneExtension.all_open (h d hd))

end KahlerExtension
