module

public import KahlerExtension.Foundations.Averages.LocalAverage

/-!
# Approximating a directional pairing

Pointwise convergence and uniform boundedness on the support
suffice for passage to the limit in Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {g u : E → ℝ} {B : ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {φ : ℝ → ℝ}

/-- Let g be C¹ with compact support, and let the continuous functions f_n take values in [0, B]
on the support of g and converge to u at each of its points. For continuous φ, the integrals of
φ(f_n) times the derivative of g in the direction v converge to the integral with u in place of
f_n. -/
theorem tendsto_directional_pairing {f : ℕ → E → ℝ}
    (hf : ∀ n, Continuous (f n))
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hφ : Continuous φ) (v : E)
    (hb : ∀ n, ∀ z ∈ tsupport g, f n z ∈ Icc (0 : ℝ) B)
    (ht : ∀ z ∈ tsupport g, Tendsto (fun n => f n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => ∫ z, φ (f n z) * fderiv ℝ g z v ∂μ) atTop
      (𝓝 (∫ z, φ (u z) * fderiv ℝ g z v ∂μ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hder : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hderint : Integrable (fun z => fderiv ℝ g z v) μ :=
    hder.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)
  have hstrong (n : ℕ) : AEStronglyMeasurable
      (fun z => φ (f n z) * fderiv ℝ g z v) μ :=
    ((hφ.comp (hf n)).mul hder).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂μ,
      ‖φ (f n z) * fderiv ℝ g z v‖ ≤ C * ‖fderiv ℝ g z v‖ := by
    filter_upwards with z
    by_cases hz : z ∈ tsupport g
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _ (hb n z hz)) (norm_nonneg _)
    · have he := fderiv_of_notMem_tsupport ℝ hz
      simp [he]
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => φ (f n z) * fderiv ℝ g z v) atTop
      (𝓝 (φ (u z) * fderiv ℝ g z v)) := by
    filter_upwards with z
    by_cases hz : z ∈ tsupport g
    · exact (hφ.continuousAt.tendsto.comp (ht z hz)).mul_const _
    · have he := fderiv_of_notMem_tsupport ℝ hz
      simp [he]
  exact tendsto_integral_of_dominated_convergence (fun z => C * ‖fderiv ℝ g z v‖)
    hstrong (hderint.norm.const_mul C) hdom hlim

end KahlerExtension
