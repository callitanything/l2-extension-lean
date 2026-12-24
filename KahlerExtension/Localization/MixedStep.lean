module

public import KahlerExtension.Foundations.Plane.Stokes

/-!
# One step of smooth comparison

Apply Stokes with the positive closed field fixed. The comparison
function in Proposition 4.1 is written as a difference g, and the
slope of the test with respect to g is nonnegative.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {w g f : E → ℝ} {c : ℝ} {R : E → E →L[ℂ] E} {u : E → ℝ}
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Let R be a smooth closed form on E, nonnegative on the support of a compactly supported C²
function f ≥ 0, and let df be a nonnegative multiple of dg at each point there. If c times the
Levi form of w is at most the sum of the Levi forms of g and u on that support, then c times the
integral of f against the mixed density of R and w is at most the integral of f against the mixed
density of R and u. -/
theorem mixed_comparison_step
    (hR : ContDiff ℝ ∞ R) (hc : IsClassicallyClosed univ R)
    (hp : ∀ z ∈ tsupport f, ∀ v, 0 ≤ formValue (R z) v)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hf0 : ∀ z, 0 ≤ f z)
    (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hfg : ∀ z ∈ tsupport f, ∃ t : ℝ, 0 ≤ t ∧ fderiv ℝ f z = t • fderiv ℝ g z)
    (hl : ∀ z ∈ tsupport f, ∀ v, c * leviValue w z v ≤ leviValue g z v + leviValue u z v)
    (a b : E) :
    c * (∫ z, f z * planeLevi (R z) a b w z ∂μ) ≤
      ∫ z, f z * planeLevi (R z) a b u z ∂μ := by
  have hR1 : ContDiffOn ℝ 1 R univ := (hR.of_le (by simp)).contDiffOn
  have hst (v : E → ℝ) (hv : ContDiff ℝ 2 v) :=
    plane_integration_by_parts (μ := μ) isOpen_univ hR1 hc hf hv
      (hfc.inter_right (isClosed_tsupport v)) (subset_univ _) a b
  have hgi : Integrable (fun z => f z * planeLevi (R z) a b g z) μ := by
    simpa using (hst g hg).2.1
  have hui : Integrable (fun z => f z * planeLevi (R z) a b u z) μ := by
    simpa using (hst u hu).2.1
  have hwi : Integrable (fun z => f z * planeLevi (R z) a b w z) μ := by
    simpa using (hst w hw).2.1
  have henergy : ∀ z, 0 ≤ planeEnergy (R z) a b (fderiv ℝ f z) (fderiv ℝ g z) := by
    intro z
    by_cases hz : z ∈ tsupport f
    · obtain ⟨t, ht, he⟩ := hfg z hz
      rw [he]
      have heq : planeEnergy (R z) a b (t • fderiv ℝ g z) (fderiv ℝ g z) =
          t * planeEnergy (R z) a b (fderiv ℝ g z) (fderiv ℝ g z) := by
        simp [planeEnergy, cyclicValue]
        ring
      rw [heq, planeEnergy_self]
      exact mul_nonneg ht (mul_nonneg (by norm_num) (hp z hz _))
    · rw [fderiv_of_notMem_tsupport ℝ hz]
      simp [planeEnergy, cyclicValue]
  have hgneg : (∫ z, f z * planeLevi (R z) a b g z ∂μ) ≤ 0 := by
    have hn := integral_nonneg (μ := μ) (show 0 ≤ (fun z => planeEnergy (R z) a b (fderiv ℝ f z) (fderiv ℝ g z)) from henergy)
    have he := (hst g hg).2.2
    simp only [Measure.restrict_univ] at he
    linarith
  have hpoint (z : E) : c * (f z * planeLevi (R z) a b w z) ≤
      f z * planeLevi (R z) a b g z + f z * planeLevi (R z) a b u z := by
    by_cases hz : z ∈ tsupport f
    · let H := fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ u) z -
        c • fderiv ℝ (fderiv ℝ w) z
      have hH (v : E) : 0 ≤ H v v + H (Complex.I • v) (Complex.I • v) := by
        have hh := hl z hz v
        dsimp [leviValue, secondReal] at hh
        simp only [H, smul_apply, smul_eq_mul, add_apply, sub_apply]
        linarith
      have hn := planeHessian_nonneg (R z) a b H (hp z hz) hH
      have heq : planeHessian (R z) a b H =
          planeLevi (R z) a b g z + planeLevi (R z) a b u z -
            c * planeLevi (R z) a b w z := by
        simp [H, planeLevi, planeHessian, cyclicValue]
        ring
      rw [heq] at hn
      nlinarith [mul_nonneg (hf0 z) hn]
    · have hzero := image_eq_zero_of_notMem_tsupport hz
      simp [hzero]
  have hi := integral_mono (hwi.const_mul c) (hgi.add hui) hpoint
  simp only [integral_const_mul] at hi
  change c * (∫ z, f z * planeLevi (R z) a b w z ∂μ) ≤
    ∫ z, (f z * planeLevi (R z) a b g z) + (f z * planeLevi (R z) a b u z) ∂μ at hi
  rw [integral_add hgi hui] at hi
  linarith

end KahlerExtension
