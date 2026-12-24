module

public import KahlerExtension.Contact.PlaneEstimates.SmoothPlanes
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Test functions for mass and closedness

The estimates of Lemma 6.1 use different functions constructed from
the same regularized pole. None of the functions depends on the
positive form to be tested.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The functions used on the two sides of the Stokes formula in Lemma 6.1(a).
The lower bound on N is eventually true at almost every point. -/
def HasPlaneMassTests (D N F : Set E) (c s K : ℝ) : Prop :=
  ∃ (θ : E → ℝ) (w : ℕ → E → ℝ),
    ContDiff ℝ 2 θ ∧ HasCompactSupport θ ∧
    (∀ z, 0 ≤ θ z) ∧ (∀ z ∈ N, θ z = 1) ∧
    (∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2) ∧
    (∀ j, ContDiff ℝ 2 (w j) ∧ tsupport θ ∩ tsupport (w j) ⊆ D ∧
      (∀ z ∈ tsupport θ, w j z ∈ Icc (0 : ℝ) s ∧ (∀ v, 0 ≤ leviValue (w j) z v)) ∧
      (∀ z ∈ tsupport (fderiv ℝ θ), w j z ≠ 0 → z ∈ F)) ∧
    (∀ᵐ z ∂(complexVolume E).restrict (N ∩ D),
      ∀ᶠ j in atTop, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue (w j) z v)

/-- The approximations to one used for the closedness part of Lemma 6.1. -/
def HasPlaneCutoffs (D N : Set E) : Prop :=
  ∃ ζ : ℕ → E → ℝ,
    (∀ j, ContDiff ℝ 2 (ζ j) ∧ N ∩ tsupport (ζ j) ⊆ D ∧
      ∀ z ∈ N, ζ j z ∈ Icc (0 : ℝ) 1 ∧ ∀ v, 0 ≤ leviValue (ζ j) z v) ∧
    (∀ᵐ z ∂(complexVolume E).restrict (N ∩ D),
      Tendsto (fun j => ζ j z) atTop (𝓝 1))

end KahlerExtension
