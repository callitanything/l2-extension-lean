module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import KahlerExtension.Foundations.Pseudoconvex.Basic

/-!
# Simultaneous extension of plurisubharmonic weights

The condition of Theorem 1.2(c) that every plurisubharmonic function on
the smaller set extends to the larger one, and its composition. Existence
of the enclosing domain is a separate argument.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D G : Set E}

/-- Every plurisubharmonic function φ on `D` extends to `G`: there is a plurisubharmonic function on
`G` that equals φ at every point of `D`. This includes the function that is identically -∞. The
inclusion `D ⊆ G` is not part of the definition. -/
def ExtendsPSH (D G : Set E) : Prop :=
  ∀ φ : E → EReal, IsPSHOn φ D → ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ D

/-- Every set has the extension property for plurisubharmonic functions with respect to itself. -/
theorem ExtendsPSH.refl (D : Set E) : ExtendsPSH D D := by
  intro φ hφ
  exact ⟨φ, hφ, fun _ _ => rfl⟩

/-- The extension property is transitive. If plurisubharmonic functions extend from `D` to `G` and
from `G` to `U`, and `D ⊆ G`, then they extend from `D` to `U`. -/
theorem ExtendsPSH.trans {U : Set E} (h : ExtendsPSH D G) (h' : ExtendsPSH G U)
    (hDG : D ⊆ G) : ExtendsPSH D U := by
  intro φ hφ
  obtain ⟨ψ, hψ, heq⟩ := h φ hφ
  obtain ⟨χ, hχ, heq'⟩ := h' ψ hψ
  exact ⟨χ, hχ, fun x hx => (heq' (hDG hx)).trans (heq hx)⟩

end KahlerExtension
