module

public import KahlerExtension.Foundations.Averages.ScalarParts
public import KahlerExtension.Contact.Weights.DualGood

/-!
# A dual estimate for scalar contractions

The additive bound is uniform over scalar contractions of the
nonnegative plurisubharmonic function in Lemma 6.3. This permits
a bounded contraction to be used before crossing the missing set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {g f : E → ℝ} {B : ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {φ : ℝ → ℝ} {v : E} {C : ℝ}

/-- Let f be smooth, let g be C¹ with compact support, and let φ be C¹ with |φ'| ≤ 1. Suppose that
on the support of g the integral of the squared derivative of f in the direction v is at most B,
and at most C over the part in `W`, and that the integral of g² over the part outside `W` is at
most 1 / (B + 1). Then the integral of φ(f) times the derivative of g in the direction v has
absolute value at most C + 2 plus the integral of g². -/
theorem smooth_dual_of_good {W : Set E} (hW : MeasurableSet W)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hφ : ContDiff ℝ 1 φ) (hdφ : ∀ x, |deriv φ x| ≤ 1)
    (hc : (∫ z in tsupport g ∩ W, (fderiv ℝ f z v) ^ 2 ∂μ) ≤ C)
    (hb : (∫ z in tsupport g, (fderiv ℝ f z v) ^ 2 ∂μ) ≤ B)
    (hex : (∫ z in tsupport g \ W, g z ^ 2 ∂μ) ≤ (B + 1)⁻¹) :
    |∫ z, φ (f z) * fderiv ℝ g z v ∂μ| ≤ C + 2 + ∫ z, g z ^ 2 ∂μ := by
  let d : E → ℝ := fun z => fderiv ℝ f z v
  let q : E → ℝ := fun z => φ (f z)
  let y : E → ℝ := fun z => fderiv ℝ q z v
  have hq : ContDiff ℝ 1 q := hφ.comp (hf.of_le (by simp))
  have hd : Continuous d := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hy : Continuous y := (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi : IntegrableOn (fun z => d z ^ 2) (tsupport g) μ :=
    (hd.pow 2).continuousOn.integrableOn_compact hgc
  have hgi : IntegrableOn (fun z => g z ^ 2) (tsupport g) μ :=
    (hg.continuous.pow 2).continuousOn.integrableOn_compact hgc
  have hygi : IntegrableOn (fun z => y z * g z) (tsupport g) μ :=
    ((hy.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left).integrableOn
  have hchain (z : E) : y z = deriv φ (f z) * d z := by
    dsimp [y, q, d]
    change (fderiv ℝ (φ ∘ f) z) v = _
    rw [fderiv_comp z ((hφ.differentiable (by norm_num)) (f z))
      ((hf.differentiable (by simp)) z)]
    simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  have hyb (z : E) : |y z| ≤ |d z| := by
    rw [hchain, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hdφ (f z))
  have hh := dual_bound_of_good_set (S := tsupport g) hW hdi hgi hygi
    (fun z _ => hyb z) hc hb hex
  have heq : (∫ z in tsupport g, y z * g z ∂μ) = ∫ z, y z * g z ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hg2 : (∫ z in tsupport g, g z ^ 2 ∂μ) = ∫ z, g z ^ 2 ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  rw [heq, hg2] at hh
  have hp := integral_directional_parts (μ := μ) hq hg hgc v
  change (∫ z, φ (f z) * fderiv ℝ g z v ∂μ) = -∫ z, y z * g z ∂μ at hp
  rw [hp, abs_neg]
  exact hh

end KahlerExtension
