module

public import KahlerExtension.Foundations.Weak.Weyl

/-!
# Comparison of strong and weak holomorphy for continuous functions

Use the weak equation on the open set in Remark 2.4, with test
functions supported inside it. Values outside the set are immaterial.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {f : E → ℂ}

/-- A holomorphic function on an open set satisfies the weak Cauchy–Riemann equation there. -/
theorem weakCR_of_holomorphic (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    WeakCR μ D f := by
  refine ⟨hf.continuousOn.locallyIntegrableOn hD.measurableSet, ?_⟩
  intro ψ hψ hψc hψs v
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hprod := integral_cutoff_product (μ := μ) (D := univ) (B := D) (h := f)
    (χ := fun _ => (1 : ℝ)) isOpen_univ hD (by simpa using hf)
    (LipschitzWith.const 1) (subset_univ _) hψ hψc hψs v
  have hzero : ∀ x ∉ D, f x * barD ψ x v = 0 := by
    intro x hx
    have hxt : x ∉ tsupport ψ := fun h => hx (hψs h)
    have he : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [barD_of_eventually_zero he]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simpa [barD] using hprod.2

/-- A continuous function on an open set that satisfies the weak Cauchy–Riemann equation there is
holomorphic on the set. -/
theorem WeakCR.holomorphic (h : WeakCR μ D f) (hD : IsOpen D) (hc : ContinuousOn f D) :
    DifferentiableOn ℂ f D := by
  obtain ⟨g, hg, he⟩ := h.holomorphic_representative hD
  have heq : EqOn f g D := Measure.eqOn_open_of_ae_eq he hD hc hg.continuousOn
  exact hg.congr heq

end KahlerExtension
