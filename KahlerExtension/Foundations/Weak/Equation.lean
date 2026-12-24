module

public import KahlerExtension.Foundations.Weak.SmallCutoffs
public import KahlerExtension.Foundations.Weak.Product
public import KahlerExtension.Foundations.Weak.Test
public import KahlerExtension.Foundations.Weak.Balance

/-!
# The Cauchy–Riemann equation for the zero extension

This is the distributional conclusion in Lemma 3.1(b) of the manuscript.
All directions and tests are intrinsic to the section. No nullity
assumption on the missing set enters the proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

/-- Distributional holomorphy tested by complex-valued compactly supported
functions of class C¹. The operator is twice the conjugate differential. -/
def WeakCR (μ : Measure E) (B : Set E) (u : E → ℂ) : Prop :=
  LocallyIntegrableOn u B μ ∧
  ∀ ψ : E → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    ∀ v : E, (∫ x, u x * barD ψ x v ∂μ) = 0

variable [FiniteDimensional ℂ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D B : Set E} {h : E → ℂ}

/-- Let `D` and `B` be open and let `h` be continuous on `B ∩ D` and square integrable on `K ∩ D`
for every compact `K ⊆ B`. The extension of `h` by zero from `B ∩ D` is locally integrable on
`B`. -/
theorem SquareIntegrableUpTo.locallyIntegrableOn_indicator
    (h2 : SquareIntegrableUpTo μ D B h) (hD : IsOpen D) (hB : IsOpen B)
    (hh : ContinuousOn h (B ∩ D)) :
    LocallyIntegrableOn ((B ∩ D).indicator h) B μ := by
  apply (locallyIntegrableOn_iff hB.isLocallyClosed).2
  intro K hKB hK
  rw [integrableOn_indicator_iff (hB.inter hD).measurableSet.nullMeasurableSet]
  have heq : (B ∩ D) ∩ K = K ∩ D := by ext x; simp only [mem_inter_iff]; constructor <;> intro hx <;> aesop
  rw [heq]
  exact h2.integrableOn hD hh hK hKB

/-- Let `D` and `B` be open and have cutoffs in the sense of `HasSmallCutoffs`. If `h` is
holomorphic on `B ∩ D` and square integrable on `K ∩ D` for every compact `K ⊆ B`, then its
extension by zero satisfies the weak Cauchy–Riemann equation on all of `B`. -/
theorem HasSmallCutoffs.weakCR (hcut : HasSmallCutoffs μ D B) (hD : IsOpen D)
    (hB : IsOpen B) (hh : DifferentiableOn ℂ h (B ∩ D))
    (h2 : SquareIntegrableUpTo μ D B h) :
    WeakCR μ B ((B ∩ D).indicator h) := by
  refine ⟨h2.locallyIntegrableOn_indicator hD hB hh.continuousOn, ?_⟩
  intro ψ hψ hc ht v
  obtain ⟨χ, hχ, hlim, hw⟩ := hcut
  obtain ⟨w, hwi, hbound⟩ := hw v
  let ν := μ.restrict (B ∩ D)
  have hF : Integrable (fun x => h x * barD ψ x v) ν :=
    h2.integrable_mul_barD hD hh.continuousOn hψ hc ht v
  have hH : Integrable (fun x => ‖h x * ψ x‖ ^ 2) ν :=
    h2.integrable_sq_mul hD hh.continuousOn hψ.continuous hc ht
  have hmeas : ∀ R, 0 < R → AEStronglyMeasurable (χ R) ν := by
    intro R hR
    obtain ⟨⟨K, hK⟩, _, _⟩ := hχ R hR
    exact hK.continuous.aestronglyMeasurable
  have hb : ∀ R, 0 < R → ∀ᵐ x ∂ν, |χ R x| ≤ 1 := by
    intro R hR
    exact Filter.Eventually.of_forall (hχ R hR).2.2
  have hlim' : ∀ᵐ x ∂ν, Tendsto (fun R => χ R x) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem (hB.inter hD).measurableSet] with x hx
    exact hlim x hx.2
  have hzero : ∀ R, 0 < R →
      Integrable (fun x => (χ R x : ℂ) * (h x * barD ψ x v) +
        (h x * ψ x) * barD (fun y => (χ R y : ℂ)) x v) ν ∧
      (∫ x, (χ R x : ℂ) * (h x * barD ψ x v) +
        (h x * ψ x) * barD (fun y => (χ R y : ℂ)) x v ∂ν) = 0 := by
    intro R hR
    obtain ⟨⟨K, hK⟩, hs, _⟩ := hχ R hR
    let : ProperSpace E := FiniteDimensional.proper ℂ E
    exact integral_cutoff_product hD hB hh hK hs hψ hc ht v
  have hresult := integral_zero_of_cutoff_identity (μ := ν) hF hH hwi hmeas hb hlim' hbound hzero
  have hid : (fun x => (B ∩ D).indicator h x * barD ψ x v) =
      (B ∩ D).indicator (fun x => h x * barD ψ x v) := by
    funext x
    by_cases hx : x ∈ B ∩ D <;> simp [hx]
  rw [hid, integral_indicator (hB.inter hD).measurableSet]
  exact hresult

end KahlerExtension
