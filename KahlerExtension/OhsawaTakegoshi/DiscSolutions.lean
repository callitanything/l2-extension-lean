module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import KahlerExtension.Foundations.Weak.Bar

/-!
# A directional weighted solution estimate

For the proof of Lemma 2.3, specify a solvability hypothesis for
affine normal coordinate w with differential l. The operator barD is
twice the usual antiholomorphic differential. No solvability assertion
is part of the definition.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

/-- A minimal solution for a normal right hand side at weight exponent k + 1.
Tangential vanishing is the closedness condition on the scalar coefficient. -/
def HasDiscSolutions (μ : Measure E) (D : Set E) (w : E → ℂ) (u : E → ℝ)
    (l : E →L[ℂ] ℂ) : Prop :=
  ∀ (k : ℕ) (b : E → ℂ), ContDiffOn ℝ ∞ b D →
    (∀ x ∈ D, ∀ v, l v = 0 → barD b x v = 0) →
    powerMass μ D w u (k+3) b < ⊤ →
    ∃ G : E → ℂ, ContDiffOn ℝ ∞ G D ∧
      (∀ x ∈ D, ∀ v, barD G x v = 2 * b x * conj (l v)) ∧
      ((k : ℝ≥0∞) + 1) * powerMass μ D w u (k+1) G ≤ powerMass μ D w u (k+3) b ∧
      ∀ p : E → ℂ, DifferentiableOn ℂ p D →
        powerMass μ D w u (k+1) G ≤ powerMass μ D w u (k+1) (fun z => G z - p z)

end KahlerExtension
