module

public import KahlerExtension.Foundations.Plane.Stokes

/-!
# Integrability of energy on a compact support

For the planar estimates in Lemma 3.3 only values of the field
on a compact set contribute to the energy.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {T : E → E →L[ℂ] E} {f : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For a continuous field T and a C² function f with compact support, the energy density
`planeEnergy` of the differential of f with itself is integrable. -/
theorem plane_energy_integrable (hT : Continuous T)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a b : E) :
    Integrable (fun z => planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ f z)) μ := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcont : Continuous (fun z => planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ f z)) := by
    unfold planeEnergy cyclicValue realTwoForm
    fun_prop
  apply (hcont.continuousOn.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
  intro z hz
  have he : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hz
  simp [planeEnergy, cyclicValue, he]

end KahlerExtension
