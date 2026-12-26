module

public import OTConverse.Separation.OneScale.LocalizedModel
public import KahlerExtension.Foundations.Plurisubharmonic.Regular
public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# A local model for the separating example

A variant of Lemma 7.1 of the converse theorem. The positive Levi lower bound near the
centre allows the next scale to compensate the negative Levi form by addition.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A compact set on the unit sphere with uniformly finite line sections supports the defect
of a smooth bump at arbitrarily small distance. Near the centre the bump has a uniform
positive Levi lower bound. -/
theorem exists_oneScale {n : ℕ} (hn : 2 ≤ n) :
    let E := EuclideanSpace ℂ (Fin n)
    ∃ (κ : ℝ) (X : Set E) (m : ℕ), 0 < κ ∧ κ < 1 ∧
      IsCompact X ∧ X ⊆ sphere (0 : E) 1 ∧ 0 < m ∧
      (∀ x v : E, v ≠ 0 → ∃ s : Finset ℂ, s.card ≤ m ∧ ∀ t : ℂ, x + t • v ∈ X → t ∈ s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧
        (∀ x, 0 ≤ b x) ∧ 1 ≤ b 0 ∧ (∀ x, 3 / 2 ≤ ‖x‖ → b x = 0) ∧
        (∀ x, ‖x‖ ≤ κ → ∀ v, ‖v‖ ^ 2 ≤ leviValue b x v) ∧
        (∀ x, (∀ y ∈ X, ε ≤ dist x y) → ∀ v, 0 ≤ leviValue b x v) := by
  let E := EuclideanSpace ℂ (Fin n)
  let X : Set E := barrierSet (barrierCoeff n) (barrierAlpha n)
  refine ⟨barrierAlpha n / 16, X, 8 * n * (n + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (barrierAlpha_bounds n).1
    positivity
  · have h := (barrierAlpha_bounds n).2.2
    linarith
  · exact barrierSet_compact _ _
  · intro x hx
    exact hx.1
  · have hn0 : 0 < n := by omega
    positivity
  · exact barrierSet_finite_sections (barrierCoeff n) (barrierCoeff_ne_zero n) (barrierAlpha n)
  · intro ε hε
    exact exists_localized_barrier_model n hε

end OTConverse
