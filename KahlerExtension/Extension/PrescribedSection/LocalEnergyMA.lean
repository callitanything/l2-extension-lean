module

public import KahlerExtension.Extension.PrescribedSection.LocalEnergyPoint
public import KahlerExtension.Extension.PrescribedSection.EnergyIntegral

/-!
# Energy inequality for a bounded test

The integral of a bounded potential's mixed Levi density against
a square is bounded by the cutoff energy, for Lemma 3.3 on a plane.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {T : E → E →L[ℂ] E} {f u : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Let T be smooth and classically closed on the whole space, and nonnegative on the support of
the C² function f, which is compact and lies in `S`. For every unit Levi test u on `S`, the
product of f² and the mixed density `planeLevi T a b u` is integrable, and its integral is at most
8 times the energy of f with respect to T. The vectors a and b are arbitrary. -/
theorem plane_caccioppoli (hT : ContDiff ℝ ∞ T)
    (hc : IsClassicallyClosed univ T) (hp : ∀ z ∈ tsupport f, ∀ v, 0 ≤ formValue (T z) v)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hu : IsUnitLeviTest S u) (hs : tsupport f ⊆ S) (a b : E) :
    Integrable (fun z => f z ^ 2 * planeLevi (T z) a b u z) μ ∧
    (∫ z, f z ^ 2 * planeLevi (T z) a b u z ∂μ) ≤
      8 * (∫ z, planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ f z) ∂μ) := by
  let F : E → ℝ := fun z => f z ^ 2
  let g : E → ℝ := fun z => (u z + 1) ^ 2
  have hF : ContDiff ℝ 2 F := hf.pow 2
  have hFc : HasCompactSupport F := by
    have heq : F = f * f := by
      funext z
      simp [F, pow_two]
    rw [heq]
    exact hfc.mul_left
  have hg : ContDiff ℝ 2 g := ((hu.1.of_le (by simp)).add contDiff_const).pow 2
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (by simp)
  have hT1 : ContDiffOn ℝ 1 T univ := (hT.of_le (by simp)).contDiffOn
  have hst (v : E → ℝ) (hv : ContDiff ℝ 2 v) :=
    plane_integration_by_parts (μ := μ) isOpen_univ hT1 hc hF hv
      (hFc.inter_right (isClosed_tsupport v)) (subset_univ _) a b
  have huI := hst u hu2
  have hgI := hst g hg
  simp only [integrableOn_univ, setIntegral_univ] at huI hgI
  have heI := plane_energy_integrable (μ := μ) hT.continuous hf hfc a b
  have hpoint (z : E) :
      2 * (F z * planeLevi (T z) a b u z) ≤
      16 * planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ f z) +
        (planeEnergy (T z) a b (fderiv ℝ F z) (fderiv ℝ g z) +
          F z * planeLevi (T z) a b g z) := by
    by_cases hz : z ∈ tsupport f
    · exact local_energy_point (T z) (hp z hz) a b z hf hu.1 (hu.2 z (hs hz)).1
        (hu.2 z (hs hz)).2
    · have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hdf : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hz
      have hFz : z ∉ tsupport F := by
        apply fun hh => hz ?_
        apply tsupport_mul_subset_left
        simpa [F, pow_two] using hh
      have hdF : fderiv ℝ F z = 0 := fderiv_of_notMem_tsupport ℝ hFz
      simp [F, hfz, hdf, hdF, planeEnergy, cyclicValue]
  have hi := integral_mono (huI.2.1.const_mul 2)
    ((heI.const_mul 16).add (hgI.1.add hgI.2.1)) hpoint
  change (∫ z, 2 * (F z * planeLevi (T z) a b u z) ∂μ) ≤
    ∫ z, 16 * planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ f z) +
      (planeEnergy (T z) a b (fderiv ℝ F z) (fderiv ℝ g z) +
        F z * planeLevi (T z) a b g z) ∂μ at hi
  have hadd := integral_add (heI.const_mul 16) (hgI.1.add hgI.2.1)
  simp only [Pi.add_apply] at hadd
  rw [integral_const_mul, hadd, integral_const_mul, integral_add hgI.1 hgI.2.1,
    hgI.2.2, add_zero] at hi
  exact ⟨huI.2.1, by linarith⟩

end KahlerExtension
