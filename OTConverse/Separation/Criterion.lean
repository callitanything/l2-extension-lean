module

public import OTConverse.Separation.Bump
public import OTConverse.Weights.Equivalence

/-!
# Separating the two extension properties

A presentation whose ambient domain is the envelope reduces the problem
to finding one plurisubharmonic function that does not extend. This
criterion is independent of the construction in Theorem 1.5.
-/

public section

noncomputable section

open Set Metric Module KahlerExtension
open scoped NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G A : Set E} {φ : E → EReal} {u : E → ℝ}

/-- A single nonextendible weight separates the two properties for every
admissible family of constants, provided the presentation uses the envelope. -/
theorem Presentation.separates_of_nonextension (h : Presentation D G A) (hD : IsBoundedDomain D)
    (hd : 2 ≤ finrank ℂ E) (hG : IsEnvelope D G) (hp : IsPSHOn φ D)
    (hno : ¬ ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ D) :
    ∀ C : ℕ → ℝ → ℝ≥0, IsOTConstant C → HasBoundedOT C D ∧ ¬ HasOT C D := by
  intro C hC
  refine ⟨h.hasBoundedOT hD hC, ?_⟩
  intro ho
  have hl := HasOT.lines (cost := C) ho hd
  have he := hl.extendsPSH hD
  rw [(envelope_of_lines hD hl.zero).1.unique hG hD.isOpen hD.isConnected.nonempty] at he
  exact hno (he φ hp)

/-- The envelope of the punctured ball is the full ball, and the punctured
ball separates the two extension properties for any normalized bump. -/
theorem PolarBump.separates (h : PolarBump A u) (hd : 2 ≤ finrank ℂ E) :
    let D := ball 0 3 \ A
    IsEnvelope D (ball 0 3) ∧
      ∀ C : ℕ → ℝ → ℝ≥0, IsOTConstant C → HasBoundedOT C D ∧ ¬ HasOT C D := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ E)
  obtain ⟨hD, p⟩ := h.presentation
  have hl := (p.hasBoundedOT hD isOTConstant_otConstant).lines hd
  have hG := (envelope_of_lines hD hl).1
  rw [envelope_eq_ball hd h.subset hD hG] at hG
  exact ⟨hG, p.separates_of_nonextension hD hd hG (h.psh.mono fun _ hx => hx.2) h.no_extension⟩

end OTConverse
