module

public import KahlerExtension.Extension.PrescribedSection.ProductEnergy
public import KahlerExtension.Extension.PrescribedSection.EnergyIntegral

/-!
# Integral product estimate on the original part

For a compact core in Lemma 3.3, the missing set is null
by Lemma 3.1. The second term is restricted to the support of
the fixed inner cutoff.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F S : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {a b : E}
  {K : ℝ} {u χ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ}

/-- Let u be a unit Levi test on `S` whose mixed density against T has integral at most M over
`F ∩ D`, where `F ⊆ S` is compact and `F \ D` is a null set. Let χ be a smooth cutoff of index n
as in Lemma 3.1(a), and let θ be a C² cutoff with values in [0, 1] and support in `F` whose
squared complex derivative is at most K |·|². The energy of θ (1 - χ) with respect to the Levi
form of u is at most 2 · 4⁻ⁿ M plus 2 K times the integral of (1 - χ)² against the Euclidean mixed
density of u over the support of θ. -/
theorem cutoff_energy_bound {M : ℝ}
    (hF : IsCompact F) (hs : F ⊆ S) (hz : μ (F \ D) = 0)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (ht : tsupport θ ⊆ F)
    (hθb : ∀ z, θ z ∈ Icc (0 : ℝ) 1)
    (hd : ∀ z v, Complex.normSq (dzPart (fderiv ℝ θ z) v) ≤ K * ‖v‖ ^ 2)
    (hu : IsUnitLeviTest S u) (hχ : IsSmoothCutoff D T n χ)
    (hi : IntegrableOn (fun z => planeLevi (T z) a b u z) (F ∩ D) μ)
    (hM : (∫ z in F ∩ D, planeLevi (T z) a b u z ∂μ) ≤ M) :
    let f := fun z => θ z * (1 - χ z)
    (∫ z, planeEnergy (smoothLeviField u z) a b (fderiv ℝ f z) (fderiv ℝ f z) ∂μ) ≤
      2 * (((4 : ℝ) ^ n)⁻¹ * M) +
        2 * K * (∫ z in tsupport θ, (1 - χ z) ^ 2 *
          planeLevi (ContinuousLinearMap.id ℂ E) a b u z ∂μ) := by
  let f : E → ℝ := fun z => θ z * (1 - χ z)
  let L : E → ℝ := fun z => planeLevi (T z) a b u z
  let Q : E → ℝ := fun z => (1 - χ z) ^ 2 * planeLevi (ContinuousLinearMap.id ℂ E) a b u z
  let P : E → ℝ := fun z => planeEnergy (smoothLeviField u z) a b (fderiv ℝ f z) (fderiv ℝ f z)
  have hf : ContDiff ℝ 2 f := hθ.mul (contDiff_const.sub (hχ.1.of_le (by simp)))
  have hfc : HasCompactSupport f := hθc.mul_right
  have hfs : tsupport f ⊆ tsupport θ := tsupport_mul_subset_left
  have hPi : Integrable P μ := plane_energy_integrable (smoothLeviField_spec hu.1).1.continuous hf hfc a b
  have hPzero : ∀ z ∉ tsupport θ, P z = 0 := by
    intro z hz
    have hfz : z ∉ tsupport f := fun hh => hz (hfs hh)
    have hd := fderiv_of_notMem_tsupport ℝ hfz
    simp [P, planeEnergy, cyclicValue, hd]
  have hQcont : Continuous Q := by
    have hdu : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      (hu.1.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)
    have hχc : Continuous χ := hχ.1.continuous
    dsimp [Q, planeLevi, planeHessian, cyclicValue]
    fun_prop
  have hQi : IntegrableOn Q (tsupport θ) μ := hQcont.continuousOn.integrableOn_compact hθc
  have hsub : tsupport θ ∩ D ⊆ F ∩ D := inter_subset_inter_left D ht
  have hLi : IntegrableOn L (tsupport θ ∩ D) μ := hi.mono_set hsub
  have hLi' : IntegrableOn L (tsupport θ) μ := by
    have he : tsupport θ ∩ D =ᵐ[μ] tsupport θ := by
      have hh : tsupport θ \ Dᶜ =ᵐ[μ] tsupport θ := sdiff_ae_eq_self.mpr (by
        apply measure_mono_null _ hz
        intro z hz
        exact ⟨ht hz.1, hz.2⟩)
      simpa [Set.sdiff_eq] using hh
    change Integrable L (μ.restrict (tsupport θ ∩ D)) at hLi
    change Integrable L (μ.restrict (tsupport θ))
    rwa [Measure.restrict_congr_set he] at hLi
  have hDae : ∀ᵐ z ∂μ.restrict F, z ∈ D := by
    apply (ae_restrict_iff' hF.measurableSet).2
    apply (ae_iff).2
    simpa only [not_imp, ← Set.mem_sdiff, Set.ofPred_mem_eq] using hz
  have hLnon : ∀ᵐ z ∂μ.restrict (F ∩ D), 0 ≤ L z := by
    have hda : ∀ᵐ z ∂μ.restrict (F ∩ D), z ∈ D :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hDae
    have hfa : ∀ᵐ z ∂μ.restrict (F ∩ D), z ∈ F :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (ae_restrict_mem hF.measurableSet)
    filter_upwards [hda, hfa] with z hzd hzf
    apply planeHessian_nonneg (T z) a b _ (hp z hzd)
    intro v
    have hh := (hu.2 z (hs hzf)).2 v
    dsimp [leviValue, secondReal] at hh
    linarith
  have hLbound : (∫ z in tsupport θ, L z ∂μ) ≤ M := by
    have hh := setIntegral_mono_set hi hLnon (Filter.Eventually.of_forall hsub)
    change (∫ z in tsupport θ ∩ D, L z ∂μ) ≤ _ at hh
    have he : tsupport θ ∩ D =ᵐ[μ] tsupport θ := by
      have hz' : μ (tsupport θ \ D) = 0 := measure_mono_null (show tsupport θ \ D ⊆ F \ D from fun z hz => ⟨ht hz.1, hz.2⟩) hz
      have hh' : tsupport θ \ Dᶜ =ᵐ[μ] tsupport θ := sdiff_ae_eq_self.mpr (by simpa [Set.sdiff_eq] using hz')
      simpa [Set.sdiff_eq] using hh'
    rw [Measure.restrict_congr_set he] at hh
    exact hh.trans hM
  have hpoint : ∀ᵐ z ∂μ.restrict (tsupport θ), P z ≤
      2 * (((4 : ℝ) ^ n)⁻¹ * L z) + 2 * K * Q z := by
    have hd' : ∀ᵐ z ∂μ.restrict (tsupport θ), z ∈ D :=
      ae_mono (Measure.restrict_mono ht le_rfl) hDae
    filter_upwards [hd', ae_restrict_mem hθc.measurableSet] with z hzd hzt
    exact cutoff_product_energy (T z) a b z hu.1 (hu.2 z (hs (ht hzt))).2 hθ
      (hχ.1.differentiable (by simp) z) (hθb z) (hχ.2.2.2.2 z hzd) (hd z)
  have hbnd := integral_mono_ae hPi.integrableOn
    ((hLi'.const_mul (2 * ((4 : ℝ) ^ n)⁻¹)).add (hQi.const_mul (2 * K)))
    (by
      filter_upwards [hpoint] with z hh
      change P z ≤ (2 * ((4 : ℝ) ^ n)⁻¹) * L z + (2 * K) * Q z
      nlinarith [hh])
  simp only [Pi.add_apply] at hbnd
  rw [integral_add (hLi'.const_mul _) (hQi.const_mul _), integral_const_mul, integral_const_mul] at hbnd
  have hPint : (∫ z, P z ∂μ) = ∫ z in tsupport θ, P z ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hPzero).symm
  change (∫ z, P z ∂μ) ≤ _
  rw [hPint]
  calc
    _ ≤ _ := hbnd
    _ ≤ _ := by
      have hcoef : 0 ≤ 2 * ((4 : ℝ) ^ n)⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLbound hcoef]

end KahlerExtension
