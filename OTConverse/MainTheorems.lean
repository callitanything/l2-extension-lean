module

public import OTConverse.Basic.Conventions
public import OTConverse.Basic.Coordinates
public import OTConverse.Separation.Construction
public import OTConverse.Separation.Criterion
import Mathlib.Tactic.TFAE

/-!
# A Converse to the Ohsawa–Takegoshi Extension Theorem for Bounded Domains

Theorems 1.3, 1.4 and 1.5. The first two theorems return a `List.TFAE`
together with the assertions about the envelope. For a single direction
of either equivalence see `OTConverse.Weights.Equivalence`. The constants
may be chosen arbitrarily subject to Lemma 2.1. The theorem
`isOTConstant_otConstant` supplies an explicit choice in all dimensions.

The universal property of the envelope, including comparison with extensions
having more than one sheet, is proved in `IsEnvelope.isExtension` and
`IsEnvelope.existsUnique_map`. For the normalized data behind `separation`
see `exists_normalized_polar_bump`.
-/

public section

noncomputable section

open Set Metric MeasureTheory Module KahlerExtension
open scoped NNReal ContDiff

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {cost : ℕ → ℝ → ℝ≥0}

/-- Theorem 1.3. Quantitative extension in every codimension is equivalent
to qualitative line extension for all weights and to a presentation across
which all plurisubharmonic functions extend. In such a presentation the
ambient domain is the envelope, and the pair is unique. The implication
from the line test to the estimates is `ExtendsWeightedLines.hasOT`. -/
theorem converse (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E) (hc : IsOTConstant cost) :
    List.TFAE [HasOT cost D, ExtendsWeightedLines D,
      ∃ G A : Set E, Presentation D G A ∧ ExtendsPSH D G] ∧
    ∀ G A : Set E, Presentation D G A → ExtendsPSH D G →
      IsEnvelope D G ∧ D ⊆ G ∧ G ⊆ closure D ∧
        ∀ G' A' : Set E, Presentation D G' A' → ExtendsPSH D G' → G' = G ∧ A' = A := by
  constructor
  · tfae_have 1 → 2 := fun ho => HasOT.lines (cost := cost) ho hd
    tfae_have 2 → 3 := fun he =>
      ⟨_, _, (envelope_of_lines hD he.zero).2, he.extendsPSH hD⟩
    tfae_have 3 → 1 := by
      rintro ⟨G, A, h, hp⟩
      exact h.hasOT hD hc hp
    tfae_finish
  · intro G A h hp
    have hG := h.envelope hD hp
    refine ⟨hG, h.subset_ambient, h.dense hD.isConnected.nonempty, ?_⟩
    intro G' A' h' hp'
    have he := (h'.envelope hD hp').unique hG hD.isOpen hD.isConnected.nonempty
    exact ⟨he, by rw [h'.omitted, h.omitted, he]⟩

/-- Theorem 1.4. For bounded-above weights, the unweighted line test and
the geometric presentation suffice. Every such presentation has a null
omitted set and contains the same schlicht envelope. Use `ExtendsLines.hasBoundedOT`
to obtain the estimates directly from the line test. -/
theorem boundedWeights (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E) (hc : IsOTConstant cost) :
    List.TFAE [HasBoundedOT cost D, ExtendsLines D (fun _ => 0),
      ∃ G A : Set E, Presentation D G A] ∧
    (ExtendsLines D (fun _ => 0) →
      ∃ H : Set E, IsBoundedDomain H ∧ IsEnvelope D H ∧ D ⊆ H ∧ H ⊆ closure D ∧
        ∀ G A : Set E, Presentation D G A → complexVolume E A = 0 ∧ H ⊆ G) := by
  constructor
  · tfae_have 1 → 2 := fun ho => HasBoundedOT.lines (cost := cost) ho hd
    tfae_have 2 → 3 := fun he => ⟨_, _, (envelope_of_lines hD he).2⟩
    tfae_have 3 → 1 := by
      rintro ⟨G, A, h⟩
      exact h.hasBoundedOT hD hc
    tfae_finish
  · intro he
    obtain ⟨hH, h⟩ := envelope_of_lines hD he
    refine ⟨_, h.domain, hH, hH.subset, extensionRegion_subset_closure _, ?_⟩
    intro G A h'
    exact ⟨h'.null hD, hH.subset_of_pseudoconvex hD.isOpen hD.isConnected.nonempty
      h'.pseudoconvex h'.subset_ambient⟩

/-- Theorem 1.5. The ball of radius three contains a nonempty compact set
polar on every complex line. Its complement in the ball separates the two
extension properties for every choice of the constants in Lemma 2.1.
The same smooth weight fails to extend for all these choices. -/
theorem separation (n : ℕ) (hn : 2 ≤ n) :
    let E := EuclideanSpace ℂ (Fin n)
    let B := ball (0 : E) 3
    ∃ (A : Set E) (u : E → ℝ), IsCompact A ∧ A.Nonempty ∧ A ⊆ B ∧
      (∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), IsPolar (sectionMap a L ⁻¹' A)) ∧
      let D := B \ A
      IsBoundedDomain D ∧ ContDiffOn ℝ ∞ u D ∧ IsPSHOn (fun x => (u x : EReal)) D ∧
      (¬ ∃ ψ : E → EReal, IsPSHOn ψ B ∧ EqOn ψ (fun x => (u x : EReal)) D) ∧
      IsEnvelope D B ∧
      ∀ C : ℕ → ℝ → ℝ≥0, IsOTConstant C → HasBoundedOT C D ∧ ¬ HasOT C D := by
  let E := EuclideanSpace ℂ (Fin n)
  have hd : 2 ≤ finrank ℂ E := by simpa [E] using hn
  let : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ E)
  obtain ⟨A, u, h⟩ := exists_normalized_polar_bump n hn
  have hsub : ball (0 : E) 3 \ A ⊆ Aᶜ := fun _ hx => hx.2
  obtain ⟨hD, p⟩ := h.presentation
  exact ⟨A, u, h.compact, h.nonempty, p.subset, h.polar, hD, h.smooth.mono hsub, h.psh.mono hsub,
    h.no_extension, h.separates hd⟩

end OTConverse
