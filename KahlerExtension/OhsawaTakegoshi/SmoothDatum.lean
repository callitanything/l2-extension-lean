module

public import KahlerExtension.OhsawaTakegoshi.StrictWeights
public import KahlerExtension.OhsawaTakegoshi.UpperLimits

/-!
# Reduction to a smooth weight for a prescribed datum

On the closure of a fixed inner domain, it suffices to treat
strictly plurisubharmonic smooth weights. The datum and the constant
in Lemma 2.3 are fixed during this approximation.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] {μ : Measure E} [μ.IsAddHaarMeasure]
  {ν : Measure S} {V D : Set E} {φ : E → EReal} {ι : S → E} {C : ℝ≥0} {b : ℝ}

/-- Let V be open with compact closure in the open set D, let φ be plurisubharmonic and bounded
below on D, and let f have finite weighted integral on the section of V. If f has an extension to
V with constant C for every smooth weight that is strictly plurisubharmonic on the closure of V
and gives f finite weighted integral, then f has an extension to V with constant C for φ. -/
theorem exists_extension_of_smooth_weights (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVD : closure V ⊆ D) (hD : IsOpen D) (hφ : IsPSHOn φ D)
    (hb : ∀ z ∈ D, (b : EReal) ≤ φ z) (hι : MeasurableSet (ι ⁻¹' V))
    {f : S → ℂ} (hfin : weightedIntegral ν (ι ⁻¹' V) f (φ ∘ ι) < ⊤)
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u →
      (∀ z ∈ closure V, ∀ w : E, w ≠ 0 → 0 < leviValue u z w) →
      weightedIntegral ν (ι ⁻¹' V) f (fun z => (u (ι z) : EReal)) < ⊤ →
      ∃ F : E → ℂ, DifferentiableOn ℂ F V ∧ EqOn (F ∘ ι) f (ι ⁻¹' V) ∧
        weightedIntegral μ V F (fun z => (u z : EReal)) ≤
          (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' V) f (fun z => (u (ι z) : EReal))) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F V ∧ EqOn (F ∘ ι) f (ι ⁻¹' V) ∧
      weightedIntegral μ V F φ ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' V) f (φ ∘ ι) := by
  obtain ⟨u, B, hu, hlim⟩ := hφ.strict_averages hD hb hVc hVD
  refine exists_extension_of_upper_weights (D := V) (w := fun n z => (u n z : EReal))
    (M := B) hV hι ?_ ?_ ?_ ?_ hfin ?_
  · intro n
    exact (continuous_coe_real_ereal.comp (hu n).1.continuous).upperSemicontinuous.upperSemicontinuousOn _
  · intro n z hz
    exact_mod_cast (hu n).2 z (subset_closure hz) |>.2.1
  · intro n z hz
    exact (hu n).2 z (subset_closure hz) |>.1
  · intro z hz
    exact hlim z (subset_closure hz)
  · intro n hn
    exact h (u n) (hu n).1 (fun z hz w hw => (hu n).2 z hz |>.2.2 w hw) hn

end KahlerExtension
