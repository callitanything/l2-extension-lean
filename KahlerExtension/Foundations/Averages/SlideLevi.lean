module

public import KahlerExtension.Foundations.Averages.Slide
public import KahlerExtension.Foundations.Levi.Levi

/-!
# Second derivatives of translated averages

Move both real derivatives onto a test kernel for Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- The real second derivative in the direction `v` of the convolution with a smooth kernel of
compact support is the convolution with the second derivative of the kernel. -/
theorem slide_second (hu : LocallyIntegrable u μ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x v : E) :
    secondReal (slide μ u k) x v = slide μ u (fun z => secondReal k z v) x := by
  let d : E → ℝ := fun z => fderiv ℝ k z v
  have hd : ContDiff ℝ ∞ d := (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport d := hc.fderiv_apply ℝ v
  have hf : DifferentiableAt ℝ (fderiv ℝ (slide μ u k)) x :=
    (((slide_contDiff hu hk hc).fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x)
  have he : (fun z => fderiv ℝ (slide μ u k) z v) = slide μ u d := by
    funext z
    exact slide_deriv hu hk hc z v
  have hsecond (z : E) : fderiv ℝ d z v = secondReal k z v := by
    have hkd : DifferentiableAt ℝ (fderiv ℝ k) z :=
      ((hk.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)
    dsimp [d, secondReal]
    rw [fderiv_clm_apply hkd (differentiableAt_const v)]
    simp
  have he' : secondReal (slide μ u k) x v =
      fderiv ℝ (fun z => fderiv ℝ (slide μ u k) z v) x v := by
    dsimp [secondReal]
    rw [fderiv_clm_apply hf (differentiableAt_const v)]
    simp
  rw [he', he, slide_deriv hu hd hdc x v]
  simp only [hsecond]

/-- The Levi form in the direction `v` of the convolution with a smooth kernel of compact support is
the convolution with the Levi form of the kernel. -/
theorem slide_levi (hu : LocallyIntegrable u μ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x v : E) :
    leviValue (slide μ u k) x v = slide μ u (fun z => leviValue k z v) x := by
  let d (w : E) : E → ℝ := fun z => fderiv ℝ k z w
  have hd (w : E) : ContDiff ℝ ∞ (d w) :=
    (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdc (w : E) : HasCompactSupport (d w) := hc.fderiv_apply ℝ w
  have hs (w : E) : (fun z => secondReal k z w) = fun z => fderiv ℝ (d w) z w := by
    funext z
    have hk' : DifferentiableAt ℝ (fderiv ℝ k) z :=
      ((hk.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)
    dsimp [d, secondReal]
    rw [fderiv_clm_apply hk' (differentiableAt_const w)]
    simp
  have hi (w : E) : Integrable (fun z => u z * secondReal k (x - z) w) μ := by
    have hh := ((hdc w).fderiv_apply ℝ w).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hu
      (((hd w).continuous_fderiv (by simp)).clm_apply continuous_const) x
    change Integrable (fun z => u z * fderiv ℝ (d w) (x - z) w) μ at hh
    convert hh using 1
    funext z
    rw [congrFun (hs w) (x - z)]
  rw [leviValue, slide_second hu hk hc, slide_second hu hk hc]
  unfold slide
  have he : (fun z => u z * leviValue k (x - z) v) = fun z =>
      (u z * secondReal k (x - z) v + u z * secondReal k (x - z) (Complex.I • v)) / 4 := by
    funext z
    simp only [leviValue]
    ring
  rw [he, integral_div, integral_add (hi v) (hi (Complex.I • v))]

end KahlerExtension
