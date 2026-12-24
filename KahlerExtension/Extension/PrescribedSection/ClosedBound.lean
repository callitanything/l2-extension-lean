module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity
public import KahlerExtension.Foundations.Plane.Stokes
public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# Interior estimate for a smooth closed form

In the planar case of Lemma 3.3, the trace mass on the support
of a fixed test controls the mixed mass on the core. The field
may vary with the smoothing radius.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {a b : E} {K : ℝ}
  {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Let T be C¹ and classically closed on the open set `N`, and nonnegative everywhere. Let θ ≥ 0
be a C² cutoff with compact support in `N` and Levi form at most K |·|². For an orthonormal pair
(a, b) and every smooth u with values in [0, 1] and nonnegative Levi form on the support of θ, the
function θ `planeLevi T a b u` is nonnegative and integrable, and its integral is at most 8 K
times the integral of `formValue T a + formValue T b` over the support of θ. -/
theorem closed_mixed_bound (hN : IsOpen N) (hT : ContDiffOn ℝ 1 T N)
    (hc : IsClassicallyClosed N T) (hp : ∀ z, ∀ v, 0 ≤ formValue (T z) v)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (ht : tsupport θ ⊆ N)
    (hθ0 : ∀ z, 0 ≤ θ z)
    (hK : 0 ≤ K) (hupper : ∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hu : IsUnitLeviTest (tsupport θ) u) :
    let X := fun z => θ z * planeLevi (T z) a b u z
    Integrable X μ ∧ (∀ z, 0 ≤ X z) ∧
      (∫ z, X z ∂μ) ≤ 8 * K * (∫ z in tsupport θ, formValue (T z) a + formValue (T z) b ∂μ) := by
  dsimp only
  let X : E → ℝ := fun z => θ z * planeLevi (T z) a b u z
  let Y : E → ℝ := fun z => u z * planeLevi (T z) a b θ z
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (by simp)
  have hst := plane_stokes (μ := μ) hN hT hc hθ hu2
    (hθc.inter_right (isClosed_tsupport u)) (inter_subset_left.trans ht) a b
  have hXzero (z : E) (hz : z ∉ N) : X z = 0 := by
    have hzt : z ∉ tsupport θ := fun h => hz (ht h)
    simp [X, image_eq_zero_of_notMem_tsupport hzt]
  have hYzero (z : E) (hz : z ∉ tsupport θ) : Y z = 0 := by
    simp [Y, planeLevi_vanish a b hz]
  have hXi : Integrable X μ := hst.1.integrable_of_forall_notMem_eq_zero hXzero
  have hYi : Integrable Y μ := hst.2.1.integrable_of_forall_notMem_eq_zero
    (fun z hz => hYzero z (fun hh => hz (ht hh)))
  have heq : (∫ z, X z ∂μ) = ∫ z, Y z ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hXzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := N)
        (fun z hz => hYzero z (fun hh => hz (ht hh)))]
    exact hst.2.2
  have hform (v : E) : ContinuousOn (fun z => formValue (T z) v) N := by
    have hh := (realTwoForm_contDiffOn hT v (Complex.I • v)).continuousOn.const_mul (1 / 2 : ℝ)
    convert hh using 1
    ext z
    rw [realTwoForm_j]
    ring
  have hia : IntegrableOn (fun z => formValue (T z) a) (tsupport θ) μ :=
    ((hform a).mono ht).integrableOn_compact hθc
  have hib : IntegrableOn (fun z => formValue (T z) b) (tsupport θ) μ :=
    ((hform b).mono ht).integrableOn_compact hθc
  have hbi : IntegrableOn (fun z => 8 * K * (formValue (T z) a + formValue (T z) b))
      (tsupport θ) μ := (hia.add hib).const_mul (8 * K)
  have hpoint (z : E) (hz : z ∈ tsupport θ) :
      Y z ≤ 8 * K * (formValue (T z) a + formValue (T z) b) := by
    have hl := planeLevi_upper (T z) a b (hp z) ha hb hab (hupper z)
    have hnon : 0 ≤ 8 * K * (formValue (T z) a + formValue (T z) b) :=
      mul_nonneg (mul_nonneg (by norm_num) hK) (add_nonneg (hp z a) (hp z b))
    have hval := (hu.2 z hz).1
    dsimp [Y]
    nlinarith [mul_nonneg hval.1 (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hval.2) hnon]
  have hcomp := integral_mono_ae hYi.integrableOn hbi (by
    filter_upwards [ae_restrict_mem hθc.measurableSet] with z hz
    exact hpoint z hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hYzero,
    integral_const_mul, integral_add hia hib] at hcomp
  refine ⟨hXi, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport θ
    · have hlev : 0 ≤ planeLevi (T z) a b u z := by
        apply planeHessian_nonneg (T z) a b _ (hp z)
        intro v
        have hh := (hu.2 z hz).2 v
        change 0 ≤ (fderiv ℝ (fderiv ℝ u) z v v +
          fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 4 at hh
        linarith
      exact mul_nonneg (hθ0 z) hlev
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [heq]
    simpa [integral_add hia hib] using hcomp

end KahlerExtension
