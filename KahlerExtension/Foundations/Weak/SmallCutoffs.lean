module

public import KahlerExtension.Foundations.Weak.Bar
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Families of cutoffs with small gradient

The input of the weak extension argument in Lemma 3.1(b). Each cutoff is
Lipschitz with support inside the open set, the family tends to one there,
and the conjugate differential in each direction decays as the parameter grows.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

/-- Bounds on a family of cutoffs in the coordinates of one section. -/
def HasSmallCutoffs (μ : Measure E) (D B : Set E) : Prop :=
  ∃ χ : ℝ → E → ℝ,
    (∀ R, 0 < R → (∃ K : ℝ≥0, LipschitzWith K (χ R)) ∧
      tsupport (χ R) ⊆ D ∧ ∀ x, |χ R x| ≤ 1) ∧
    (∀ x ∈ D, Tendsto (fun R => χ R x) atTop (𝓝 1)) ∧
    ∀ v : E, ∃ w : E → ℝ, IntegrableOn w (B ∩ D) μ ∧
      ∀ R, 0 < R → ∀ᵐ x ∂μ.restrict (B ∩ D),
        (R * ‖barD (fun y => (χ R y : ℂ)) x v‖) ^ 2 ≤ w x

end KahlerExtension
