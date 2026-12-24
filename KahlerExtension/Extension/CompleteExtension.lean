module

public import KahlerExtension.Contact.AmbientPseudoconvex
public import KahlerExtension.Cutoffs.KahlerDomain
public import KahlerExtension.Extension.FromClosed
public import KahlerExtension.OhsawaTakegoshi.BoundedBelow

/-!
# Transferring the pseudoconvex estimate to complete Kähler domains

Theorem 1.1 with precisely the pseudoconvex estimate of Lemma 2.3
as analytic input. The second form only asks for the connected
hyperplane case with a lower bound on the weight. In both forms
the section is arbitrary, including a section of dimension zero.
-/

public section

noncomputable section

open Set Topology Metric Module
open scoped NNReal ENNReal ContDiff

namespace KahlerExtension

universe u

variable {E S : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
  {D : Set E} {A : E → E →L[ℂ] E} {φ : E → EReal} {k : ℕ}

/-- Theorem 1.1 in codimension `k > 0` from any form of Lemma 2.3. A constant `cost k d` for
bounded pseudoconvex domains of diameter `d` holds with the same value on `D`. -/
theorem IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_bound
    (h : IsBoundedCompleteKahlerDomain D A) {cost : ℕ → ℝ → ℝ≥0}
    (hot : IsOhsawaTakegoshiBound.{u} cost)
    (hk0 : 0 < k) (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (hφ : IsPSHOn φ D) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L)
      φ (cost k (diam D)) := by
  have hpc : 2 ≤ finrank ℂ E → IsPseudoconvex (ambientRegion (complexVolume E) D A) := by
    intro hdim
    let : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ E)
    exact h.isClassicallyClosed.isPseudoconvex_ambientRegion h.contDiffOn h.pos h.complete
      h.isBounded
  obtain ⟨M, _, _, e, he, rfl, hd⟩ := h.exists_model
  have hh := hot.of_closed_region hd he h.contDiffOn_one h.pos h.isClassicallyClosed
    h.isConnected h.isBounded hpc hk a L φ hφ
  simpa only [ite_eq_right hk0.ne'] using hh

/-- Theorem 1.1 from hyperplane extension on connected pseudoconvex sets of diameter at most
`d` for weights bounded below, with a constant `C d ≥ 1` that depends neither on the dimension
nor on the lower bound. The constant in codimension `k` is `C (diam D) ^ k`. -/
theorem IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_boundedBelowHyperplane
    (h : IsBoundedCompleteKahlerDomain D A) (C : ℝ → ℝ≥0)
    (hc₁ : ∀ d, 0 ≤ d → 1 ≤ C d)
    (hot : ∀ d, 0 ≤ d → HasBoundedBelowHyperplaneExtension.{u} d (C d))
    (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (hφ : IsPSHOn φ D) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L)
      φ (C (diam D) ^ k) := by
  by_cases hk0 : k = 0
  · subst k
    rw [pow_zero]
    exact hasExtensionEstimate_codim_zero a L (by simpa using hk) D φ
  exact h.hasExtensionEstimate_of_bound (IsOhsawaTakegoshiBound.of_boundedBelowHyperplane C hc₁ hot)
    (Nat.pos_of_ne_zero hk0) hk a L hφ

end KahlerExtension
