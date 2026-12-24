module

public import KahlerExtension.Foundations.Weak.Classical
public import KahlerExtension.OhsawaTakegoshi.LocalFamily
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Holomorphic limits of locally bounded families

The compact support of a test function allows passage to the limit
under the weak Cauchy–Riemann equation in Remark 2.4. Continuity then
identifies the pointwise limit with its holomorphic representative.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {f : E → ℂ} {F : ℕ → E → ℂ}

/-- If a locally bounded sequence of holomorphic functions on the open set D converges pointwise
on D to a continuous function f, then f satisfies the Cauchy–Riemann equations on D in the sense
of distributions. -/
theorem LocallyBoundedFamily.weakCR_limit (h : LocallyBoundedFamily D F)
    (hD : IsOpen D) (hh : ∀ n, DifferentiableOn ℂ (F n) D) (hc : ContinuousOn f D)
    (hf : ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    WeakCR μ D f := by
  refine ⟨hc.locallyIntegrableOn hD.measurableSet, ?_⟩
  intro ψ hψ hψc hψs v
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  obtain ⟨M, hM0, hM⟩ := h.on_compact hK hψs
  have hbar : Continuous (fun z => barD ψ z v) := by
    unfold barD
    exact ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      (continuous_const.mul ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hstrong : ∀ n, AEStronglyMeasurable (fun z => F n z * barD ψ z v) (μ.restrict K) := by
    intro n
    exact (((hh n).continuousOn.mono hψs).mul hbar.continuousOn).aestronglyMeasurable hK.measurableSet
  have hbound : Integrable (fun z => M * ‖barD ψ z v‖) (μ.restrict K) :=
    (hbar.norm.const_mul M).continuousOn.integrableOn_compact hK
  have hdom : ∀ n, ∀ᵐ z ∂μ.restrict K, ‖F n z * barD ψ z v‖ ≤ M * ‖barD ψ z v‖ := by
    intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM n z hz) (norm_nonneg _)
  have hlim : ∀ᵐ z ∂μ.restrict K,
      Tendsto (fun n => F n z * barD ψ z v) atTop (𝓝 (f z * barD ψ z v)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact (hf z (hψs hz)).mul_const _
  have hconv := tendsto_integral_of_dominated_convergence _ hstrong hbound hdom hlim
  have hzero (q : E → ℂ) : ∀ x ∉ K, q x * barD ψ x v = 0 := by
    intro x hx
    have he : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [barD_of_eventually_zero he, mul_zero]
  have hseq : (fun n => ∫ z in K, F n z * barD ψ z v ∂μ) = fun _ => 0 := by
    funext n
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero (F n))]
    exact (weakCR_of_holomorphic hD (hh n)).2 ψ hψ hψc hψs v
  rw [hseq] at hconv
  have heq := tendsto_nhds_unique hconv tendsto_const_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero f)]
  exact heq

/-- A locally bounded sequence of holomorphic functions on an open set D has a subsequence
converging pointwise on D to a holomorphic function. -/
theorem LocallyBoundedFamily.holomorphic_subseq (h : LocallyBoundedFamily D F)
    (hD : IsOpen D) (hh : ∀ n, DifferentiableOn ℂ (F n) D) :
    ∃ (σ : ℕ → ℕ) (f : E → ℂ), StrictMono σ ∧ DifferentiableOn ℂ f D ∧
      ∀ x ∈ D, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨σ, f, hσ, hc, hf⟩ := h.subseq hh
  have hsub : LocallyBoundedFamily D (fun n => F (σ n)) := by
    intro x hx
    obtain ⟨r, hr, hrD, M, hM⟩ := h x hx
    exact ⟨r, hr, hrD, M, fun n => hM (σ n)⟩
  have hw : WeakCR (complexVolume E) D f :=
    hsub.weakCR_limit hD (fun n => hh (σ n)) hc hf
  exact ⟨σ, f, hσ, hw.holomorphic hD hc, hf⟩

end KahlerExtension
