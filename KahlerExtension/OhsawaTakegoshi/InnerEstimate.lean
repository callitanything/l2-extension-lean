module

public import KahlerExtension.OhsawaTakegoshi.SmoothDatum
public import KahlerExtension.OhsawaTakegoshi.ExhaustLimit
public import KahlerExtension.Foundations.Pseudoconvex.RegularSublevel

/-!
# Inner estimates with smooth weights suffice

On each regular inner set in Lemma 2.3 it suffices to treat the
original datum and smooth strictly plurisubharmonic weights.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]
  {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure S} {D : Set E} {φ : E → EReal} {ι : S → E}
  {C : ℝ≥0} {b : ℝ} {Dₙ : ℕ → Set E}

/-- Let φ be plurisubharmonic and bounded below on the open set D, exhausted by increasing
regular strict sublevels Dₙ with closure in D. Suppose that for every n, every datum holomorphic
on the whole section of D and every smooth weight strictly plurisubharmonic on the closure of Dₙ,
the extension estimate holds on Dₙ with constant C. Then it holds on D for φ with constant C. -/
theorem hasExtensionEstimate_of_inner (hφ : IsPSHOn φ D) (hD : IsOpen D)
    (hb : ∀ z ∈ D, (b : EReal) ≤ φ z) (hι : Continuous ι) [OpensMeasurableSpace S]
    (ho : ∀ n, IsRegularStrictSublevel (Dₙ n)) (hm : Monotone Dₙ)
    (hsub : ∀ n, closure (Dₙ n) ⊆ D) (he : (⋃ n, Dₙ n) = D)
    (h : ∀ n, ∀ f : S → ℂ, DifferentiableOn ℂ f (ι ⁻¹' D) →
      ∀ u : E → ℝ, ContDiff ℝ ∞ u →
      (∀ z ∈ closure (Dₙ n), ∀ w : E, w ≠ 0 → 0 < leviValue u z w) →
      weightedIntegral ν (ι ⁻¹' (Dₙ n)) f (fun z => (u (ι z) : EReal)) < ⊤ →
      ∃ F : E → ℂ, DifferentiableOn ℂ F (Dₙ n) ∧ EqOn (F ∘ ι) f (ι ⁻¹' (Dₙ n)) ∧
        weightedIntegral μ (Dₙ n) F (fun z => (u z : EReal)) ≤
          (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' (Dₙ n)) f (fun z => (u (ι z) : EReal))) :
    HasExtensionEstimate μ ν D ι φ C := by
  intro f hf hfin
  have htop : (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  apply exists_extension_of_exhaustion (μ := μ) (Dₙ := Dₙ)
    (fun n => (ho n).isOpen) hm he hφ htop
  intro n
  have hinc : Dₙ n ⊆ D := (subset_closure : Dₙ n ⊆ closure (Dₙ n)).trans (hsub n)
  have hdata : weightedIntegral ν (ι ⁻¹' Dₙ n) f (φ ∘ ι) ≤
      weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) :=
    weightedIntegral_mono_set (preimage_mono hinc)
  have hfin' : weightedIntegral ν (ι ⁻¹' Dₙ n) f (φ ∘ ι) < ⊤ := lt_of_le_of_lt hdata hfin
  obtain ⟨F, hF, heq, hbound⟩ := exists_extension_of_smooth_weights (μ := μ) (ν := ν)
    (C := C) (ho n).isOpen (ho n).1 (hsub n) hD hφ hb
    ((ho n).isOpen.preimage hι).measurableSet hfin' (h n f hf)
  refine ⟨F, hF, heq, hbound.trans ?_⟩
  gcongr

end KahlerExtension
