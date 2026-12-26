module

public import OTConverse.Basic.Implications

/-!
# The two conventions for plurisubharmonic weights

On a domain, requiring a plurisubharmonic weight to be finite somewhere
only removes the identically negative infinite weight. This changes neither
the choice of constants in Lemma 2.1 nor the extension condition on
plurisubharmonic functions in Theorem 1.3. The corresponding equivalences
for the holomorphic extension conditions are in Basic.Implications.
-/

public section

noncomputable section

open Set Metric Module KahlerExtension
open scoped NNReal

namespace OTConverse

/-- Lemma 2.1 has the same admissible constants if the weight is required
to be nontrivial on the ambient domain. -/
theorem isOTConstant_iff_nontrivial {cost : ℕ → ℝ → ℝ≥0} :
    IsOTConstant cost ↔
      (∀ k : ℕ, 0 < k → MonotoneOn (cost k) (Ioi 0)) ∧
      ∀ {X S : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
        [MeasurableSpace X] [BorelSpace X] [MeasurableSpace S] [BorelSpace S],
        ∀ k : ℕ, 0 < k → finrank ℂ S + k = finrank ℂ X →
        ∀ δ : ℝ, 0 < δ → ∀ G : Set X, IsBoundedDomain G → IsPseudoconvex G → diam G ≤ δ →
        ∀ (a : X) (L : S →ₗᵢ[ℂ] X) (φ : X → EReal), IsPSHOn φ G → (∃ z ∈ G, φ z ≠ ⊥) →
          HasExtensionEstimate (complexVolume X) (complexVolume S) G (sectionMap a L) φ
            (cost k δ) := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X S _ _ _ _ _ _ _ _ _ _ k hk hd δ hδ G hG hpc hb a L φ hp _
    exact h k hk hd δ hδ G hG hpc hb a L φ hp
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X S _ _ _ _ _ _ _ _ _ _ k hk hd δ hδ G hG hpc hb a L φ hp
    by_cases hf : ∃ z ∈ G, φ z ≠ ⊥
    · exact h k hk hd δ hδ G hG hpc hb a L φ hp hf
    push Not at hf
    exact hasExtensionEstimate_of_weight_bot
      (hG.isOpen.preimage (sectionMap_isometry a L).continuous) hf _

/-- If the weight is nontrivial on the smaller domain, every extension
is nontrivial on the larger domain. -/
theorem extendsPSH_iff_nontrivial_both {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {D G : Set E} (hs : D ⊆ G) :
    ExtendsPSH D G ↔ ∀ φ : E → EReal, IsPSHOn φ D → (∃ z ∈ D, φ z ≠ ⊥) →
      ∃ ψ : E → EReal, IsPSHOn ψ G ∧ (∃ z ∈ G, ψ z ≠ ⊥) ∧ EqOn ψ φ D := by
  rw [extendsPSH_iff_nontrivial]
  constructor
  · intro h φ hp hf
    obtain ⟨ψ, hψ, he⟩ := h φ hp hf
    obtain ⟨z, hz, hfin⟩ := hf
    exact ⟨ψ, hψ, ⟨z, hs hz, by rwa [he hz]⟩, he⟩
  · intro h φ hp hf
    obtain ⟨ψ, hψ, _, he⟩ := h φ hp hf
    exact ⟨ψ, hψ, he⟩

end OTConverse
