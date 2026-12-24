module

public import KahlerExtension.Foundations.Levi.LeviNorm

/-!
# Smooth strictly pseudoconvex inner sets

The regular case of the hyperplane estimate in Lemma 2.3 is formulated
using a smooth defining function on a neighborhood of the closure.
This convention permits disconnected open sets.
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}

/-- A relatively compact negative sublevel, with positive Levi form
and a nonvanishing differential on the zero level. -/
def IsRegularStrictSublevel (D : Set E) : Prop :=
  IsCompact (closure D) ∧ ∃ (U : Set E) (u : E → ℝ), IsOpen U ∧ closure D ⊆ U ∧
    ContDiff ℝ ∞ u ∧ D = {z ∈ U | u z < 0} ∧
    (∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < leviValue u z v) ∧
    ∀ z ∈ U, u z = 0 → fderiv ℝ u z ≠ 0

/-- A regular strict sublevel set is open. -/
theorem IsRegularStrictSublevel.isOpen (h : IsRegularStrictSublevel D) : IsOpen D := by
  obtain ⟨_, U, u, hU, _, hu, rfl, _, _⟩ := h
  exact hU.inter (isOpen_lt hu.continuous continuous_const)

/-- A regular strict sublevel set is bounded. -/
theorem IsRegularStrictSublevel.isBounded (h : IsRegularStrictSublevel D) :
    Bornology.IsBounded D := by
  exact h.1.isBounded.subset subset_closure

end KahlerExtension
