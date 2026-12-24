module

public import KahlerExtension.Cutoffs.Smooth.ComponentsMetric
public import KahlerExtension.Cutoffs.Smooth.EnergyLimit
public import KahlerExtension.Cutoffs.Smooth.WeakSmooth
public import KahlerExtension.Foundations.Weak.Weyl

/-!
# The smooth cutoff lemma and local removal

Lemma 3.1. The form is given by its continuous positive quadratic
field and the length metrics of the connected components. The ball
can be replaced by a convex open set. Local integrability of the data
is tested on compact subsets of this set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {m : ℕ} {B : Set E}

/-- Lemma 3.1(b) on a convex open set B that meets D. Given cutoffs as in Lemma 3.1(a) and finite
trace mass of the continuous nonnegative form on B ∩ D, the set B \ D is null. Every holomorphic
function on B ∩ D that is square integrable on K ∩ D for each compact K ⊆ B extends
holomorphically to B. -/
theorem HasSmoothCutoffs.removal (h : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (b : OrthonormalBasis (Fin m) ℂ E) (hB : IsOpen B)
    (hc : Convex ℝ B) (hne : (B ∩ D).Nonempty)
    (hm : (∫⁻ z in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂μ) < ∞) :
    μ (B \ D) = 0 ∧
    ∀ f : E → ℂ, DifferentiableOn ℂ f (B ∩ D) → SquareIntegrableUpTo μ D B f →
      ∃ F, DifferentiableOn ℂ F B ∧ EqOn F f (B ∩ D) := by
  have hs := h.small hD hB b hA hp hm
  exact ⟨hs.null hD hB hc hne, fun f hf h2 => hs.extend hD hB hf h2⟩

/-- Lemma 3.1 for a continuous positive definite form on D whose path distance is complete on
each component. Smooth cutoffs as in (a) exist. For every convex open U that meets D and has
finite trace mass on U ∩ D, the set U \ D is null, the Dirichlet integrals over U of every such
cutoff sequence tend to zero, and holomorphic functions on U ∩ D with square integrals finite on
K ∩ D for compact K ⊆ U extend to U. -/
theorem IsCompleteOnComponents.hasSmoothCutoffs_and_removal (h : IsCompleteOnComponents D A)
    (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v)
    (b : OrthonormalBasis (Fin m) ℂ E) :
    HasSmoothCutoffs D A ∧
    ∀ U : Set E, IsOpen U → Convex ℝ U → (U ∩ D).Nonempty →
      (∫⁻ z in U ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂μ) < ∞ →
      μ (U \ D) = 0 ∧
      (∀ u : ℕ → E → ℝ, (∀ j, IsSmoothCutoff D A j (u j)) →
        Tendsto (fun j => ∫⁻ z in U, ENNReal.ofReal (‖realGradient (u j) z‖ ^ 2) ∂μ)
          atTop (𝓝 0)) ∧
      ∀ f : E → ℂ, DifferentiableOn ℂ f (U ∩ D) → SquareIntegrableUpTo μ D U f →
        ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ D) := by
  have hD := h.isOpen
  have hs := h.hasSmoothCutoffs hA hp
  refine ⟨hs, ?_⟩
  intro U hU hconv hne hm
  obtain ⟨hnull, hext⟩ := hs.removal hD hA (formValue_nonneg_of_pos hp) b hU hconv hne hm
  exact ⟨hnull, fun u hu => smooth_gradient_tendsto_zero hu b hD.measurableSet hm, hext⟩

end KahlerExtension
