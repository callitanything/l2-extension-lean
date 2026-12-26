module

public import OTConverse.Weights.Continuation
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

Use `oneWeight` for the four conditions together. For individual implications,
apply `ExtendsLines.hasOTAt`, `HasPointEstimate.hasOTAt` or `HasPointEstimate.lines`
directly. The unweighted hypothesis is separate in each of these results.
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

/-- A uniform point estimate for one weight extends that weight to the
envelope supplied by the unweighted line test. -/
theorem HasPointEstimate.extend_weight (he : HasPointEstimate D φ) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) :
    ∃ ψ : E → EReal, IsPSHOn ψ (extensionRegion D) ∧ EqOn ψ φ D := by
  obtain ⟨hG, h⟩ := envelope_of_lines hD hl
  exact he.extend_weight_of_continuation hD.isOpen hG.pseudoconvex.isOpen hG.subset
    (extensionRegion_subset_closure D) h.lines hp (fun f hf _ => hG.extendsHolomorphic f hf)

/-- Under the unweighted line test, a weight that extends to the envelope
admits the estimates in every positive codimension. -/
theorem hasOTAt_of_extended_weight (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hc : IsOTConstant cost)
    (he : ∃ ψ : E → EReal, IsPSHOn ψ (extensionRegion D) ∧ EqOn ψ φ D) :
    HasOTAt cost D φ := by
  obtain ⟨ψ, hψ, he⟩ := he
  exact (envelope_of_lines hD hl).2.transfer hD hc hψ he

/-- Qualitative extension from lines gives the full estimates at the same
weight, for any family of constants satisfying Lemma 2.1. -/
theorem ExtendsLines.hasOTAt (he : ExtendsLines D φ) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) (hc : IsOTConstant cost) :
    HasOTAt cost D φ :=
  hasOTAt_of_extended_weight hD hl hc (he.extend_weight hD hl hp)

/-- A uniform bound at points gives the estimates on arbitrary affine
sections. The resulting constants are independent of the point bound. -/
theorem HasPointEstimate.hasOTAt (he : HasPointEstimate D φ) (hD : IsBoundedDomain D)
    (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) (hc : IsOTConstant cost) :
    HasOTAt cost D φ :=
  hasOTAt_of_extended_weight hD hl hc (he.extend_weight hD hl hp)

/-- The point test implies qualitative line extension at the same weight.
In particular a single nonextendible datum disproves the point test. -/
theorem HasPointEstimate.lines (he : HasPointEstimate D φ) (hD : IsBoundedDomain D)
    (hd : 2 ≤ finrank ℂ E) (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) :
    ExtendsLines D φ :=
  HasOTAt.lines (cost := otConstant) (he.hasOTAt hD hl hp isOTConstant_otConstant) hd

/-- Theorem 4.1. The point estimate has one constant for the specified weight,
whereas the estimate for every codimension uses the constants of Lemma 2.1. -/
theorem oneWeight (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E)
    (hc : IsOTConstant cost) (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D) :
    List.TFAE [ExtendsLines D φ, HasPointEstimate D φ,
      ∃ ψ : E → EReal, IsPSHOn ψ (extensionRegion D) ∧ EqOn ψ φ D,
      HasOTAt cost D φ] := by
  tfae_have 1 → 3 := fun he => he.extend_weight hD hl hp
  tfae_have 2 → 3 := fun he => he.extend_weight hD hl hp
  tfae_have 3 → 4 := hasOTAt_of_extended_weight hD hl hc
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

/-- Theorem 1.3, from qualitative line extension to quantitative extension
for all weights. The zero weight supplies the unweighted hypothesis. -/
theorem ExtendsWeightedLines.hasOT (he : ExtendsWeightedLines D) (hD : IsBoundedDomain D)
    (hc : IsOTConstant cost) : HasOT cost D :=
  (envelope_of_lines hD he.zero).2.hasOT hD hc (he.extendsPSH hD)

/-- Theorem 1.4, from the unweighted line test to quantitative extension
for every plurisubharmonic weight bounded above on `D`. -/
theorem ExtendsLines.hasBoundedOT (he : ExtendsLines D (fun _ => 0)) (hD : IsBoundedDomain D)
    (hc : IsOTConstant cost) : HasBoundedOT cost D :=
  (envelope_of_lines hD he).2.hasBoundedOT hD hc

end OTConverse
