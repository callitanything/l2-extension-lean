module

public import KahlerExtension.OhsawaTakegoshi.RemoveTruncation
public import KahlerExtension.OhsawaTakegoshi.Hyperplane

/-!
# The connected hyperplane input for bounded-below weights

The reductions in Lemma 2.3 and Remark 2.4 leave a single
codimension-one problem on connected domains. The constant is fixed
before the dimension or any bound on the weight is specified.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Module
open scoped NNReal ENNReal

namespace KahlerExtension

universe u

/-- The extension estimate with constant `C` holds for affine hyperplane sections of every bounded
connected pseudoconvex set of diameter at most `d`, in all dimensions, and for every
plurisubharmonic weight that is bounded below on the set. The lower bound may depend on the weight
and the set, and `C` does not depend on it. -/
def HasBoundedBelowHyperplaneExtension (d : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
    finrank ℂ S + 1 = finrank ℂ E →
    ∀ D : Set E, IsPseudoconvex D → IsConnected D → Bornology.IsBounded D → diam D ≤ d →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal), IsPSHOn φ D →
      (∃ b : ℝ, ∀ z ∈ D, (b : EReal) ≤ φ z) →
      HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ C

/-- The hyperplane estimate on connected pseudoconvex domains of diameter at most d for weights
bounded below implies the same estimate for all plurisubharmonic weights, with the same constant
C. -/
theorem HasBoundedBelowHyperplaneExtension.all_weights {d : ℝ} {C : ℝ≥0}
    (h : HasBoundedBelowHyperplaneExtension.{u} d C) : HasConnectedHyperplaneExtension.{u} d C := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hconn hb hdiam a L φ hφ
  apply hasExtensionEstimate_of_truncations hD.isOpen hφ
  intro n
  apply h hdim D hD hconn hb hdiam a L (truncateWeight φ n) (hφ.truncate n)
  refine ⟨-(n : ℝ), ?_⟩
  intro z hz
  exact le_max_right _ _

/-- Suppose that C d ≥ 1 and that the hyperplane estimate for weights bounded below holds with
constant C d, for every diameter bound d ≥ 0. Then the extension estimate of Lemma 2.3 holds in
every codimension k ≥ 1 with constant (C (diam D))^k. -/
theorem IsOhsawaTakegoshiBound.of_boundedBelowHyperplane (C : ℝ → ℝ≥0) (hc : ∀ d, 0 ≤ d → 1 ≤ C d)
    (h : ∀ d, 0 ≤ d → HasBoundedBelowHyperplaneExtension.{u} d (C d)) :
    IsOhsawaTakegoshiBound.{u} (fun k d => C d ^ k) := by
  exact IsOhsawaTakegoshiBound.of_connectedHyperplane C hc
    (fun d hd => HasBoundedBelowHyperplaneExtension.all_weights (h d hd))

end KahlerExtension
