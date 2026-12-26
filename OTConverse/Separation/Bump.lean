module

public import OTConverse.Separation.Punctured

/-!
# A plurisubharmonic bump outside a compact set

`PolarBump A u` records the geometric and analytic data of the example in
Theorem 1.5. In applications one can use the value at zero and the vanishing
on the outer shell without unfolding the iterative construction.
-/

public section

noncomputable section

open Set Metric KahlerExtension
open scoped ContDiff

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A smooth plurisubharmonic function off a compact set with polar line
sections. We normalize the lower bound at the origin and the outer radius. -/
structure PolarBump (A : Set E) (u : E → ℝ) : Prop where
  /-- The omitted set is compact in the ambient space. -/
  compact : IsCompact A
  /-- The omitted set is inside the ball of radius two. -/
  subset : A ⊆ ball 0 2
  /-- The center belongs to the domain of the function. -/
  zero_notMem : (0 : E) ∉ A
  /-- Each line meets the omitted set in a polar set, possibly empty. -/
  polar : ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), IsPolar (sectionMap a L ⁻¹' A)
  /-- The function is smooth on the whole complement. -/
  smooth : ContDiffOn ℝ ∞ u Aᶜ
  /-- The function is plurisubharmonic on the whole complement. -/
  psh : IsPSHOn (fun z => (u z : EReal)) Aᶜ
  /-- The center has value at least one. -/
  one_le : 1 ≤ u 0
  /-- The function vanishes on and outside the sphere of radius two. -/
  vanishes : ∀ z : E, 2 ≤ ‖z‖ → u z = 0

variable [FiniteDimensional ℂ E] {A : Set E} {u : E → ℝ}

/-- Removing the compact set from the ball gives a bounded domain with
the presentation in Theorem 1.4(c′). -/
theorem PolarBump.presentation (h : PolarBump A u) :
    IsBoundedDomain (ball 0 3 \ A) ∧ Presentation (ball 0 3 \ A) (ball 0 3) A :=
  presentation_ball_sdiff h.compact h.subset h.zero_notMem h.polar

/-- The restriction of the bump to the punctured ball has no
plurisubharmonic extension to the ball. -/
theorem PolarBump.no_extension [Nontrivial E] (h : PolarBump A u) :
    ¬ ∃ ψ : E → EReal, IsPSHOn ψ (ball 0 3) ∧ EqOn ψ (fun z => (u z : EReal)) (ball 0 3 \ A) :=
  no_extension_of_bump h.subset h.zero_notMem h.one_le h.vanishes

/-- A bump cannot have an empty exceptional set in positive dimension. -/
theorem PolarBump.nonempty [Nontrivial E] (h : PolarBump A u) : A.Nonempty := by
  by_contra hem
  exact h.no_extension ⟨_, h.psh.mono (fun x _ hx => hem ⟨x, hx⟩), fun _ _ => rfl⟩

end OTConverse
