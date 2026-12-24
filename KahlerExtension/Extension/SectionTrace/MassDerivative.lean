module

public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth dependence on a translation of the section

Differentiation in the ambient space only differentiates the smooth
coefficient. The fixed test on the section has compact support in Lemma 7.1.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S}
  [ν.IsAddHaarMeasure] {u : E → ℝ} {θ : S → ℝ}

/-- Translate a weighted integral over a linear section. -/
def translatedMass (ν : Measure S) (L : S →ₗᵢ[ℂ] E) (θ : S → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ z, θ z * u (x + L z) ∂ν

/-- If θ and u are C² and θ has compact support, then `translatedMass ν L θ u` is a C² function of
the translation. -/
theorem translatedMass_contDiff_two (L : S →ₗᵢ[ℂ] E) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (translatedMass ν L θ u) := by
  let F : E → S → ℝ := fun x z => θ z * u (x + L z)
  have hmap : ContDiff ℝ 2 (fun q : E × S => q.1 + L q.2) :=
    contDiff_fst.add ((L.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp contDiff_snd)
  have hF : ContDiff ℝ 2 (Function.uncurry F) := by
    change ContDiff ℝ 2 (fun q : E × S => θ q.2 * u (q.1 + L q.2))
    exact (hθ.comp contDiff_snd).mul (hu.comp hmap)
  have hp : ContDiff ℝ 2 (fun x => ∫ z in tsupport θ, F x z ∂ν) :=
    hF.parametric_integral hc Subset.rfl hc.measure_ne_top
  have heq : (fun x => ∫ z in tsupport θ, F x z ∂ν) = translatedMass ν L θ u := by
    funext x
    unfold translatedMass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [F, image_eq_zero_of_notMem_tsupport hz]
  rwa [heq] at hp

/-- If u is C¹ and θ is continuous with compact support, then the derivative of the translated
mass of u in the direction v is the translated mass of the derivative of u in the direction v. -/
theorem translatedMass_deriv (L : S →ₗᵢ[ℂ] E) (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hu : ContDiff ℝ 1 u) (x v : E) :
    fderiv ℝ (translatedMass ν L θ u) x v =
      translatedMass ν L θ (fun y => fderiv ℝ u y v) x := by
  let F : E → S → ℝ := fun x z => θ z * u (x + L z)
  let J : E × S → (E →L[ℝ] ℝ) := fun q => θ q.2 • fderiv ℝ u (q.1 + L q.2)
  have hmap : Continuous (fun q : E × S => q.1 + L q.2) :=
    continuous_fst.add (L.continuous.comp continuous_snd)
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun q : E × S => θ q.2 * u (q.1 + L q.2))
    exact (hθ.comp continuous_snd).mul (hu.continuous.comp hmap)
  have hJ : Continuous J := by
    dsimp [J]
    exact (hθ.comp continuous_snd).smul ((hu.continuous_fderiv (by norm_num)).comp hmap)
  have hd (y : E) (z : S) : fderiv ℝ (fun y => F y z) y = J (y, z) := by
    have hh := ((hu.differentiable (by norm_num) (y + L z)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (L z))).const_mul (θ z)
    simpa [F, J] using hh.fderiv
  have hdiff : ∀ z ∈ tsupport θ, DifferentiableOn ℝ (fun y => F y z) univ := by
    intro z hz y hy
    exact (((hu.differentiable (by norm_num) _).comp y
      ((differentiableAt_id).add_const (L z))).const_mul (θ z)).differentiableWithinAt
  have hdercont : ContinuousOn (fun q : E × S => fderiv ℝ (fun y => F y q.2) q.1)
      (univ ×ˢ tsupport θ) := by
    have he : (fun q : E × S => fderiv ℝ (fun y => F y q.2) q.1) = J := by
      funext q
      exact hd q.1 q.2
    rw [he]
    exact hJ.continuousOn
  have hint := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := ν)
    (u := univ) (k := tsupport θ) (s := tsupport θ) (x₀ := x)
    univ_mem hc hc.measurableSet hc.measure_ne_top Subset.rfl hF.continuousOn hdiff hdercont
  have heq : (fun y => ∫ z in tsupport θ, F y z ∂ν) = translatedMass ν L θ u := by
    funext y
    unfold translatedMass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [F, image_eq_zero_of_notMem_tsupport hz]
  rw [heq] at hint
  rw [hint.fderiv]
  have hJi : IntegrableOn (fun z => J (x, z)) (tsupport θ) ν :=
    (hJ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hc
  have hdi : Integrable (fun z => fderiv ℝ (fun y => F y z) x) (ν.restrict (tsupport θ)) := by
    have he : (fun z => fderiv ℝ (fun y => F y z) x) = (fun z => J (x, z)) := by
      funext z
      exact hd x z
    rw [he]
    exact hJi
  rw [ContinuousLinearMap.integral_apply hdi v]
  unfold translatedMass
  calc
    _ = ∫ z in tsupport θ, θ z * fderiv ℝ u (x + L z) v ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hd]
      simp [J, smul_eq_mul]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]

end KahlerExtension
