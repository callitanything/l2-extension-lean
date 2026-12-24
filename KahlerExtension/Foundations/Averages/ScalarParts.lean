module

public import KahlerExtension.Foundations.Levi.LeviContinuous
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for a single direction

The directional energy bound and the local mass estimate in Lemma 6.3
use the first and second derivative identities on the entire plane.
Only the test function needs compact support.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {g f : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts** for the derivative in one real direction `v`. Both functions are
continuously differentiable, and only g needs compact support. -/
theorem integral_directional_parts (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : E) :
    (∫ z, f z * fderiv ℝ g z v ∂μ) = -∫ z, fderiv ℝ f z v * g z ∂μ := by
  have hfc : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgc : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₁ : Integrable (fun z => fderiv ℝ f z v * g z) μ :=
    (hfc.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h₂ : Integrable (fun z => f z * fderiv ℝ g z v) μ :=
    (hf.continuous.mul hgc).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have h₃ : Integrable (fun z => f z * g z) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun z _ => (hf.differentiable (by norm_num)) z)
    (fun z _ => (hg.differentiable (by norm_num)) z)

/-- The Levi form in a fixed direction is symmetric under integration: ∫ g L(f) = ∫ f L(g), where L
is the Levi form in the direction `v`. Both functions are twice continuously differentiable, and
only g needs compact support. -/
theorem integral_levi_parts (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (v : E) :
    (∫ z, g z * leviValue f z v ∂μ) = ∫ z, f z * leviValue g z v ∂μ := by
  have hdir (u : E) :
      (∫ z, g z * fderiv ℝ (fderiv ℝ f) z u u ∂μ) =
        ∫ z, f z * fderiv ℝ (fderiv ℝ g) z u u ∂μ := by
    have hfd : ContDiff ℝ 1 (fun z => fderiv ℝ f z u) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hgd : ContDiff ℝ 1 (fun z => fderiv ℝ g z u) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hfder (z : E) : fderiv ℝ (fun y => fderiv ℝ f y u) z u =
        fderiv ℝ (fderiv ℝ f) z u u := by
      rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) z) (differentiableAt_const u)]
      simp
    have hgder (z : E) : fderiv ℝ (fun y => fderiv ℝ g y u) z u =
        fderiv ℝ (fderiv ℝ g) z u u := by
      rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) z) (differentiableAt_const u)]
      simp
    have h₁ := integral_directional_parts (μ := μ) hfd (hg.of_le (by norm_num)) hc u
    have h₂ := integral_directional_parts (μ := μ) (hf.of_le (by norm_num)) hgd
      (hc.fderiv_apply ℝ u) u
    simp only [hfder, hgder] at h₁ h₂
    have hcomm : (∫ z, g z * fderiv ℝ (fderiv ℝ f) z u u ∂μ) =
        ∫ z, fderiv ℝ (fderiv ℝ f) z u u * g z ∂μ := by
      congr 1
      funext z
      ring
    rw [hcomm]
    linarith
  have hInt (u : E → ℝ) (hu : ContDiff ℝ 2 u) (t : E → ℝ)
      (ht : Continuous t) (htc : HasCompactSupport t) (v : E) :
      Integrable (fun z => t z * fderiv ℝ (fderiv ℝ u) z v v) μ := by
    have hh : Continuous (fun z => fderiv ℝ (fderiv ℝ u) z v v) :=
      (((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const
    exact (ht.mul hh).integrable_of_hasCompactSupport htc.mul_right
  have hsecg (u : E) : HasCompactSupport (fun z => fderiv ℝ (fderiv ℝ g) z u u) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport g)
    intro z hz
    by_contra hn
    have hn' : z ∉ tsupport (fderiv ℝ g) := fun h => hn ((tsupport_fderiv_subset ℝ) h)
    have he := fderiv_of_notMem_tsupport ℝ hn'
    apply hz
    simp [he]
  have hInt' (u : E) : Integrable (fun z => f z * fderiv ℝ (fderiv ℝ g) z u u) μ := by
    have hh : Continuous (fun z => fderiv ℝ (fderiv ℝ g) z u u) :=
      (((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const
    exact (hf.continuous.mul hh).integrable_of_hasCompactSupport (hsecg u).mul_left
  unfold leviValue secondReal
  simp_rw [← mul_div_assoc, mul_add]
  rw [integral_div, integral_div,
    integral_add (hInt f hf g hg.continuous hc v) (hInt f hf g hg.continuous hc (Complex.I • v)),
    integral_add (hInt' v) (hInt' (Complex.I • v)), hdir v, hdir (Complex.I • v)]

end KahlerExtension
