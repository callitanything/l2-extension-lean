module

public import KahlerExtension.Foundations.Current.ClassicTest
public import KahlerExtension.Foundations.Current.TestIntegrable

/-!
# Differentiating one factor in Stokes' formula

The product of the first function and a derivative of the second has
compact support inside the domain in Lemma 6.1. The two supports
need not separately lie inside it.
-/

public section

noncomputable section

open Complex Set Filter MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {T : E → E →L[ℂ] E} {f g : E → ℝ}

/-- One term in the integration by parts for a closed form on the open set `D`, when the supports of
f and g intersect in a compact subset of `D`. The closedness integrand of the derivative of f,
multiplied by the derivative of g in the direction `w`, and f times the closedness integrand of the
derivative of this directional derivative, are integrable, and their integrals have sum zero. -/
theorem cyclic_product_integral (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hk : IsCompact (tsupport f ∩ tsupport g)) (hs : tsupport f ∩ tsupport g ⊆ D)
    (a b v w : E) :
    let X := fun z => fderiv ℝ g z w * cyclicValue (fderiv ℝ f z) (T z) a b v
    let Y := fun z => f z * cyclicValue ((fderiv ℝ (fderiv ℝ g) z).flip w) (T z) a b v
    IntegrableOn X D μ ∧ IntegrableOn Y D μ ∧
      (∫ z in D, X z ∂μ) + (∫ z in D, Y z ∂μ) = 0 := by
  let H : E → ℝ := fun z => fderiv ℝ g z w
  have hH : ContDiff ℝ 1 H := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hHder (z : E) : fderiv ℝ H z = (fderiv ℝ (fderiv ℝ g) z).flip w := by
    dsimp [H]
    rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      (differentiableAt_const w)]
    simp
  have htestsub : tsupport (fun z => f z * H z) ⊆ tsupport f ∩ tsupport g := by
    apply subset_inter tsupport_mul_subset_left
    exact tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ w)
  have htestcompact : HasCompactSupport (fun z => f z * H z) :=
    hk.of_isClosed_subset (isClosed_tsupport _) htestsub
  have htest := hc.exteriorTest_eq_zero (μ := μ) hD (hT) ((hf.of_le (by norm_num)).mul hH)
    htestcompact (htestsub.trans hs) a b v
  have hcoeff (c d : E) : ContinuousOn (fun z => realTwoForm (T z) c d) D :=
    (realTwoForm_contDiffOn hT c d).continuousOn
  have hcyc (j : E → E →L[ℝ] ℝ) (hj : Continuous j) :
      ContinuousOn (fun z => cyclicValue (j z) (T z) a b v) D := by
    unfold cyclicValue
    exact ((((hj.clm_apply continuous_const).continuousOn.mul (hcoeff b v)).add
      ((hj.clm_apply continuous_const).continuousOn.mul (hcoeff v a))).add
      ((hj.clm_apply continuous_const).continuousOn.mul (hcoeff a b)))
  have hcontf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcontH : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  let X : E → ℝ := fun z => H z * cyclicValue (fderiv ℝ f z) (T z) a b v
  let Y : E → ℝ := fun z => f z * cyclicValue (fderiv ℝ H z) (T z) a b v
  have hXc : ContinuousOn X (tsupport f ∩ tsupport g) :=
    (hH.continuous.continuousOn.mul (hcyc _ hcontf)).mono hs
  have hYc : ContinuousOn Y (tsupport f ∩ tsupport g) :=
    (hf.continuous.continuousOn.mul (hcyc _ hcontH)).mono hs
  have hXzero (z : E) (hz : z ∉ tsupport f ∩ tsupport g) : X z = 0 := by
    by_cases hzf : z ∈ tsupport f
    · have hzg : z ∉ tsupport g := fun h => hz ⟨hzf, h⟩
      simp [X, H, fderiv_of_notMem_tsupport ℝ hzg]
    · simp [X, fderiv_of_notMem_tsupport ℝ hzf, cyclicValue]
  have hYzero (z : E) (hz : z ∉ tsupport f ∩ tsupport g) : Y z = 0 := by
    by_cases hzf : z ∈ tsupport f
    · have hzg : z ∉ tsupport g := fun h => hz ⟨hzf, h⟩
      have hzH : z ∉ tsupport H := fun hh => hzg ((tsupport_fderiv_apply_subset ℝ w) hh)
      simp [Y, fderiv_of_notMem_tsupport ℝ hzH, cyclicValue]
    · have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hzf
      simp [Y, hfz]
  have hXi : IntegrableOn X D μ :=
    (hXc.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero hXzero
  have hYi : IntegrableOn Y D μ :=
    (hYc.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero hYzero
  have heq : EqOn (fun z => cyclicValue (fderiv ℝ (fun z => f z * H z) z) (T z) a b v)
      (fun z => X z + Y z) D := by
    intro z hz
    dsimp only
    rw [fderiv_fun_mul ((hf.differentiable (by norm_num)) z) (hH.differentiable (by norm_num) z)]
    simp [X, Y, cyclicValue, smul_apply, smul_eq_mul]
    ring
  refine ⟨hXi, ?_, ?_⟩
  · simpa only [Y, hHder] using hYi
  · have hh : (∫ z in D, X z + Y z ∂μ) = 0 := by
      have hh' : (∫ z in D, cyclicValue (fderiv ℝ (fun z => f z * H z) z) (T z) a b v ∂μ) = 0 := htest
      rw [setIntegral_congr_fun hD.measurableSet heq] at hh'
      exact hh'
    rw [integral_add hXi hYi] at hh
    simpa only [X, Y, H, hHder] using hh

end KahlerExtension
