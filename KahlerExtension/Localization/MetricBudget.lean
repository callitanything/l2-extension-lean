module

public import KahlerExtension.Foundations.Plane.Stokes
public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# The metric term in the localization estimate

In Proposition 4.1 the cutoff derivative is supported where either
the bounded potential vanishes nearby or the metric is smooth on a
fixed compact set. The latter contribution is independent of the potential.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Let T be a C¹ closed form on the open set D, θ a compactly supported C² function and F a
compact subset of D. There is one C ≥ 0 such that, for every C² function u with values in [0, 1]
on the support of θ, for which the supports of θ and u meet only in D and those of dθ and u only
in F, the mixed density of T and u times θ is integrable with integral at most C. -/
theorem compact_metric_integral (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ)
    (hF : IsCompact F) (hFD : F ⊆ D) (a b : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      tsupport θ ∩ tsupport u ⊆ D →
      (∀ z ∈ tsupport θ, u z ∈ Icc (0 : ℝ) 1) →
      tsupport (fderiv ℝ θ) ∩ tsupport u ⊆ F →
      Integrable (fun z => θ z * planeLevi (T z) a b u z) μ ∧
      (∫ z, θ z * planeLevi (T z) a b u z ∂μ) ≤ C := by
  have hcoeff (v w : E) : ContinuousOn (fun z => realTwoForm (T z) v w) D :=
    (realTwoForm_contDiffOn hT v w).continuousOn
  have hθder : Continuous (fderiv ℝ (fderiv ℝ θ)) :=
    ((hθ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hcyc (v w t : E) : ContinuousOn
      (fun z => cyclicValue ((fderiv ℝ (fderiv ℝ θ) z).flip t) (T z) v w t) D := by
    unfold cyclicValue
    simp only [ContinuousLinearMap.flip_apply]
    exact ((((hθder.clm_apply continuous_const).clm_apply continuous_const).continuousOn.mul (hcoeff w t)).add
      (((hθder.clm_apply continuous_const).clm_apply continuous_const).continuousOn.mul (hcoeff t v))).add
      (((hθder.clm_apply continuous_const).clm_apply continuous_const).continuousOn.mul (hcoeff v w))
  have hlevi : ContinuousOn (fun z => planeLevi (T z) a b θ z) D := by
    exact ((hcyc a (Complex.I • a) b).add (hcyc a (Complex.I • a) (Complex.I • b))).add
      (hcyc b (Complex.I • b) a) |>.add (hcyc b (Complex.I • b) (Complex.I • a))
  let H : E → ℝ := fun z => |planeLevi (T z) a b θ z|
  have hHi : IntegrableOn H F μ := (hlevi.abs.mono hFD).integrableOn_compact hF
  refine ⟨∫ z in F, H z ∂μ, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  intro u hu hs hub hsupport
  have hk : IsCompact (tsupport θ ∩ tsupport u) :=
    hθc.inter_right (isClosed_tsupport u)
  have hst := plane_stokes (μ := μ) hD hT hc hθ hu hk hs a b
  have hzeroX (z : E) (hz : z ∉ D) : θ z * planeLevi (T z) a b u z = 0 := by
    by_cases hzt : z ∈ tsupport θ
    · have hzu : z ∉ tsupport u := fun h => hz (hs ⟨hzt, h⟩)
      rw [planeLevi_vanish a b hzu, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul]
  have hXi : Integrable (fun z => θ z * planeLevi (T z) a b u z) μ :=
    hst.1.integrable_of_forall_notMem_eq_zero hzeroX
  have hzeroY (z : E) (hz : z ∉ F) : u z * planeLevi (T z) a b θ z = 0 := by
    by_cases hzu : z ∈ tsupport u
    · have hzder : z ∉ tsupport (fderiv ℝ θ) := fun h => hz (hsupport ⟨h, hzu⟩)
      have hz2 : fderiv ℝ (fderiv ℝ θ) z = 0 := fderiv_of_notMem_tsupport ℝ hzder
      simp [planeLevi, planeHessian, cyclicValue, hz2]
    · rw [image_eq_zero_of_notMem_tsupport hzu, zero_mul]
  have hYi : IntegrableOn (fun z => u z * planeLevi (T z) a b θ z) F μ :=
    ((hu.continuous.continuousOn.mul hlevi).mono hFD).integrableOn_compact hF
  refine ⟨hXi, ?_⟩
  have hzeroYD (z : E) (hz : z ∉ D) : u z * planeLevi (T z) a b θ z = 0 :=
    hzeroY z (fun h => hz (hFD h))
  have hYeq : (∫ z in D, u z * planeLevi (T z) a b θ z ∂μ) =
      ∫ z in F, u z * planeLevi (T z) a b θ z ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroYD,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroY]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroX, hst.2.2, hYeq]
  apply setIntegral_mono_on hYi hHi hF.measurableSet
  intro z hz
  by_cases hzt : z ∈ tsupport θ
  · have hu0 := (hub z hzt).1
    have hu1 := (hub z hzt).2
    dsimp [H]
    calc
      u z * planeLevi (T z) a b θ z ≤ u z * |planeLevi (T z) a b θ z| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hu0
      _ ≤ |planeLevi (T z) a b θ z| := by nlinarith [abs_nonneg (planeLevi (T z) a b θ z)]
  · rw [planeLevi_vanish a b hzt]
    simp [H]

end KahlerExtension
