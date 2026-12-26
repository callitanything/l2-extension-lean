module

public import OTConverse.Weights.Bounds
public import OTConverse.Weights.Removal
public import OTConverse.Sections.Transfer
public import OTConverse.Envelope.Existence
import Mathlib.Tactic.TFAE

/-!
# Extension for one weight

Theorem 4.1 of *A Converse to the Ohsawa–Takegoshi Extension Theorem
for Bounded Domains*. The unweighted line hypothesis supplies the
envelope. Both qualitative line extension for a weight and a uniform
point estimate give local upper bounds there. Removal then gives the
weight needed for extension in every codimension.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Module KahlerExtension
open scoped NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G A : Set E} {φ : E → EReal} {cost : ℕ → ℝ → ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A weight with qualitative line extension extends to the envelope
provided by the unweighted line hypothesis. -/
theorem ExtendsLines.extend_weight (he : ExtendsLines D φ) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) :
    ∃ ψ : E → EReal, IsPSHOn ψ (extensionRegion D) ∧ EqOn ψ φ D := by
  obtain ⟨hG, h⟩ := envelope_of_lines hD hl
  apply h.lines.extend_psh hD.isOpen hG.pseudoconvex.isOpen hG.subset hp
  exact fun _ hx => he.locally_bounded hD hG h.lines hp hx (h.dense hD.isConnected.nonempty hx.1)

/-- Theorem 4.1. The point estimate has one constant for the specified weight,
whereas the estimate for every codimension uses the constants of Lemma 2.1. -/
theorem oneWeight (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E)
    (hc : IsOTConstant cost) (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) :
    List.TFAE [ExtendsLines D φ, HasPointEstimate D φ,
      ∃ ψ : E → EReal, IsPSHOn ψ (extensionRegion D) ∧ EqOn ψ φ D,
      HasOTAt cost D φ] := by
  obtain ⟨hG, h⟩ := envelope_of_lines hD hl
  tfae_have 1 → 3 := fun he => he.extend_weight hD hl hp
  tfae_have 2 → 3 := by
    intro he
    apply h.lines.extend_psh hD.isOpen hG.pseudoconvex.isOpen hG.subset hp
    exact fun _ hx => he.locally_bounded hD.isOpen hG h.lines hp hx
      (h.dense hD.isConnected.nonempty hx.1)
  tfae_have 3 → 4 := by
    rintro ⟨ψ, hψ, he⟩
    exact h.transfer hD hc hψ he
  tfae_have 4 → 1 := fun he => HasOTAt.lines (cost := cost) he hd
  tfae_have 4 → 2 := fun he => HasOTAt.points (cost := cost) he (by omega)
  tfae_finish

/-- A presentation suffices for extension with all bounded-above weights. -/
theorem Presentation.hasBoundedOT (h : Presentation D G A) (hD : IsBoundedDomain D)
    (hc : IsOTConstant cost) : HasBoundedOT cost D := by
  rintro φ hp ⟨M, hM⟩
  obtain ⟨ψ, hψ, he⟩ := h.lines.extend_psh hD.isOpen h.domain.isOpen h.subset_ambient hp
    (fun _ _ => ⟨univ, univ_mem, M, fun y hy => hM y hy.2⟩)
  exact h.transfer hD hc hψ he

omit [MeasurableSpace E] [BorelSpace E] in
/-- Condition (b) of Theorem 1.3 extends all plurisubharmonic weights to the
same envelope, without any bound assumed on the holomorphic extensions. -/
theorem ExtendsWeightedLines.extendsPSH (he : ExtendsWeightedLines D) (hD : IsBoundedDomain D) :
    ExtendsPSH D (extensionRegion D) := by
  exact fun φ hp => (he φ hp).extend_weight hD he.zero hp

end OTConverse
