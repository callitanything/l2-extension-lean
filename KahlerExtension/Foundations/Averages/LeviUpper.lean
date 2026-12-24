module

public import KahlerExtension.Foundations.Averages.ScalarParts
public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# A local mass bound with no boundary term

The bound for one summand in (6.12), obtained by integration by parts. The volume of the support of
the cutoff appears explicitly in the bound because it is later integrated over the translates.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F : Set E} {f : E → ℝ} {K : ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {M : ℝ} {γ : E → ℝ}

/-- Let γ be a nonnegative twice differentiable cutoff with compact support that equals 1 on the
compact set `F` and has Levi form at most `K` times the squared norm. Let f be smooth with values in
[0, M] on the support of γ, and suppose that f² has nonnegative Levi form there in the unit
direction `v`. Then the integral over `F` of the Levi form of f² in the direction `v` is at most M²
K times the volume of the support of γ. -/
theorem local_levi_upper (hF : IsCompact F) (hγ : ContDiff ℝ 2 γ) (hγc : HasCompactSupport γ)
    (hγ0 : ∀ z, 0 ≤ γ z) (hγF : ∀ z ∈ F, γ z = 1)
    (hK : 0 ≤ K) (hu : ∀ z v, leviValue γ z v ≤ K * ‖v‖ ^ 2)
    (hf : ContDiff ℝ ∞ f) (hb : ∀ z ∈ tsupport γ, f z ∈ Icc (0 : ℝ) M)
    (v : E) (hv : ‖v‖ = 1)
    (hl : ∀ z ∈ tsupport γ, 0 ≤ leviValue (fun x => f x ^ 2) z v) :
    (∫ z in F, leviValue (fun x => f x ^ 2) z v ∂μ) ≤ M ^ 2 * K * μ.real (tsupport γ) := by
  let u : E → ℝ := fun z => leviValue (fun x => f x ^ 2) z v
  let t : E → ℝ := fun z => leviValue γ z v
  have hucont (j : E → ℝ) (hj : ContDiff ℝ 2 j) : Continuous (fun z => leviValue j z v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : E => (x, v)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : E × E => leviValue j q.1 q.2) ∘ (fun x : E => (x, v))) z
    exact ContinuousAt.comp (f := fun x : E => (x, v)) (x := z)
      (leviValue_continuousAt (p := z) hj.contDiffAt v) hp
  have hfu : ContDiff ℝ 2 (fun x => f x ^ 2) := (hf.of_le (by simp)).pow 2
  have huc : Continuous u := hucont _ hfu
  have htc : Continuous t := hucont _ hγ
  have hFint : Integrable (F.indicator u) μ :=
    (integrable_indicator_iff hF.measurableSet).2 (huc.continuousOn.integrableOn_compact hF)
  have hγu : Integrable (fun z => γ z * u z) μ :=
    (hγ.continuous.mul huc).integrable_of_hasCompactSupport hγc.mul_right
  have hfg : Integrable (fun z => f z ^ 2 * t z) μ := by
    have htcomp : HasCompactSupport t := by
      apply hγc.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport γ)
      intro z hz
      by_contra hn
      have hd : z ∉ tsupport (fderiv ℝ γ) := fun hh => hn ((tsupport_fderiv_subset ℝ) hh)
      have he := fderiv_of_notMem_tsupport ℝ hd
      apply hz
      simp [t, leviValue, secondReal, he]
    exact ((hf.continuous.pow 2).mul htc).integrable_of_hasCompactSupport htcomp.mul_left
  have hboundInt : Integrable ((tsupport γ).indicator (fun _ => M ^ 2 * K)) μ :=
    (integrable_indicator_iff hγc.measurableSet).2 (integrableOn_const hγc.measure_ne_top)
  have h₁ : (∫ z in F, u z ∂μ) ≤ ∫ z, γ z * u z ∂μ := by
    rw [← integral_indicator hF.measurableSet]
    apply integral_mono_ae hFint hγu
    filter_upwards with z
    by_cases hzF : z ∈ F
    · simp [hzF, hγF z hzF]
    · rw [indicator_of_notMem hzF]
      by_cases hz : z ∈ tsupport γ
      · exact mul_nonneg (hγ0 z) (hl z hz)
      · simp [image_eq_zero_of_notMem_tsupport hz]
  have h₂ : (∫ z, f z ^ 2 * t z ∂μ) ≤
      ∫ z, (tsupport γ).indicator (fun _ => M ^ 2 * K) z ∂μ := by
    apply integral_mono_ae hfg hboundInt
    filter_upwards with z
    by_cases hz : z ∈ tsupport γ
    · rw [indicator_of_mem hz]
      have hbound := hb z hz
      have hsquare : f z ^ 2 ≤ M ^ 2 := by nlinarith [hbound.1, hbound.2, sq_nonneg (f z + M)]
      have htupper : t z ≤ K := by
        have hh := hu z v
        simpa [t, hv] using hh
      calc
        _ ≤ f z ^ 2 * K := mul_le_mul_of_nonneg_left htupper (sq_nonneg _)
        _ ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right hsquare hK
    · rw [indicator_of_notMem hz]
      have hd : z ∉ tsupport (fderiv ℝ γ) := fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
      have he := fderiv_of_notMem_tsupport ℝ hd
      simp [t, leviValue, secondReal, he]
  have hparts : (∫ z, γ z * u z ∂μ) = ∫ z, f z ^ 2 * t z ∂μ :=
    integral_levi_parts (μ := μ) hfu hγ hγc v
  calc
    _ ≤ ∫ z, γ z * u z ∂μ := h₁
    _ = ∫ z, f z ^ 2 * t z ∂μ := hparts
    _ ≤ ∫ z, (tsupport γ).indicator (fun _ => M ^ 2 * K) z ∂μ := h₂
    _ = M ^ 2 * K * μ.real (tsupport γ) := by
      rw [integral_indicator hγc.measurableSet]
      simp [integral_const, mul_comm]

end KahlerExtension
