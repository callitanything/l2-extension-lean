module

public import KahlerExtension.Foundations.WeightedIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Passing the extension estimate to the original domain

The last step of Theorem 1.1 and Remark 7.2 of the manuscript. A map ι
parametrizes the section, with its own measure ν. The hypotheses separate
the estimate on the larger domain from continuation inside the section.
Any given finite nonnegative constant is preserved. Nothing in this step
requires positivity or finiteness of the density at every point.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KahlerExtension

/-- If `D` ⊆ G ⊆ closure `D`, then `G` and `D` have the same closure. -/
theorem closure_eq_of_sandwich {E : Type*} [TopologicalSpace E] {D G : Set E}
    (hDG : D ⊆ G) (hGD : G ⊆ closure D) : closure G = closure D := by
  exact Subset.antisymm (closure_minimal hGD isClosed_closure) (closure_mono hDG)

/-- If `D` is bounded and `D` ⊆ G ⊆ closure `D`, then `G` is bounded and has the same diameter as
`D`. -/
theorem bounded_diam_of_sandwich {E : Type*} [MetricSpace E] {D G : Set E}
    (hD : Bornology.IsBounded D) (hDG : D ⊆ G) (hGD : G ⊆ closure D) :
    Bornology.IsBounded G ∧ Metric.diam G = Metric.diam D := by
  have hG : Bornology.IsBounded G := hD.closure.subset hGD
  refine ⟨hG, ?_⟩
  calc
    Metric.diam G = Metric.diam (closure G) := (Metric.diam_closure G).symm
    _ = Metric.diam (closure D) := by rw [closure_eq_of_sandwich hDG hGD]
    _ = Metric.diam D := Metric.diam_closure D

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]

/-- The conclusion of the extension estimate for the indicated domain,
weight, parametrization of the section, and constant. -/
def HasExtensionEstimate (μ : Measure E) (ν : Measure S) (D : Set E)
    (ι : S → E) (φ : E → EReal) (C : ℝ≥0) : Prop :=
  ∀ f : S → ℂ, DifferentiableOn ℂ f (ι ⁻¹' D) →
    weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) < ∞ →
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D F φ ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι)

/-- Every holomorphic function f on `X` with finite weighted integral for the weight `φ` has a
holomorphic function g on `Y` that equals f on `X` and whose weighted integral over `Y` for the
weight `ψ` equals that of f over `X`. This is the part of Lemma 7.1 that the extension estimate
uses. -/
def HasNormPreservingContinuation (ν : Measure S) (X Y : Set S)
    (φ ψ : S → EReal) : Prop :=
  ∀ f : S → ℂ, DifferentiableOn ℂ f X → weightedIntegral ν X f φ < ∞ →
    ∃ g : S → ℂ, DifferentiableOn ℂ g Y ∧ EqOn g f X ∧
      weightedIntegral ν Y g ψ = weightedIntegral ν X f φ

variable {μ : Measure E} {ν : Measure S} {D G : Set E}
  {ι : S → E} {φ ψ : E → EReal} {C : ℝ≥0}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The weighted integral over a measurable set depends only on the values of the function and the
weight on this set. -/
theorem weightedIntegral_congr_on (hD : MeasurableSet D) {f g : E → ℂ}
    (hfg : EqOn f g D) (hφ : EqOn φ ψ D) :
    weightedIntegral μ D f φ = weightedIntegral μ D g ψ := by
  apply setLIntegral_congr_fun hD
  intro x hx
  change weightedDensity (f x) (φ x) = weightedDensity (g x) (ψ x)
  rw [hfg hx, hφ hx]

/-- Let `D` be a measurable subset of `G`, and let the weights φ and ψ agree on `D`. Suppose that
the extension estimate holds on `G` with weight ψ, and that every holomorphic function with finite
weighted integral on the section of `D` continues holomorphically to the section of `G` with the
same weighted integral. Then the extension estimate holds on `D` with weight φ and the same
constant. -/
theorem HasExtensionEstimate.transfer (hG : HasExtensionEstimate μ ν G ι ψ C)
    (hD : MeasurableSet D) (hDG : D ⊆ G) (hφ : EqOn ψ φ D)
    (hcont : HasNormPreservingContinuation ν (ι ⁻¹' D) (ι ⁻¹' G) (φ ∘ ι) (ψ ∘ ι)) :
    HasExtensionEstimate μ ν D ι φ C := by
  intro f hf hfin
  obtain ⟨g, hg, hgf, heq⟩ := hcont f hf hfin
  obtain ⟨F, hF, hFg, hbound⟩ := hG g hg (by rw [heq]; exact hfin)
  refine ⟨F, hF.mono hDG, ?_, ?_⟩
  · intro x hx
    exact (hFg (hDG hx)).trans (hgf hx)
  · calc
      weightedIntegral μ D F φ = weightedIntegral μ D F ψ :=
        weightedIntegral_congr_on hD (fun _ _ => rfl) hφ.symm
      _ ≤ weightedIntegral μ G F ψ := weightedIntegral_mono_set hDG
      _ ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' G) g (ψ ∘ ι) := hbound
      _ = (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) := by rw [heq]

/-- If the section is the whole space, parametrized by the identity with the same measure, the
extension estimate holds with constant 1. -/
theorem hasExtensionEstimate_id (μ : Measure E) (D : Set E) (φ : E → EReal) :
    HasExtensionEstimate μ μ D id φ 1 := by
  intro f hf hfin
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa using hf
  · intro x hx
    rfl
  · simp

end KahlerExtension
