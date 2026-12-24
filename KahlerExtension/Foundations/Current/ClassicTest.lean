module

public import KahlerExtension.Foundations.Current.TestProduct
public import KahlerExtension.Foundations.Current.ClassicalForm

/-!
# The local Stokes identity on the original domain

The weak test in Definition 5.1 vanishes on the original domain.
Use the product rule and the classical closedness equation for each
ordered triple of constant real vectors.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]
  [μ.IsAddHaarMeasure]

/-- **Stokes' formula** for a closed form on the open set `D` with continuously differentiable
coefficients. The closedness test vanishes for every continuously differentiable function with
compact support in `D` and all triples of constant vectors. -/
theorem IsClassicallyClosed.exteriorTest_eq_zero (h : IsClassicallyClosed D A) (hD : IsOpen D)
    (hA : ContDiffOn ℝ 1 A D) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ D) (v w t : E) :
    exteriorTest μ D A f v w t = 0 := by
  let g₁ : E → ℝ := fun z => realTwoForm (A z) w t
  let g₂ : E → ℝ := fun z => realTwoForm (A z) t v
  let g₃ : E → ℝ := fun z => realTwoForm (A z) v w
  have hg₁ : ContDiffOn ℝ 1 g₁ D := realTwoForm_contDiffOn hA w t
  have hg₂ : ContDiffOn ℝ 1 g₂ D := realTwoForm_contDiffOn hA t v
  have hg₃ : ContDiffOn ℝ 1 g₃ D := realTwoForm_contDiffOn hA v w
  obtain ⟨hi₁, hz₁⟩ := localized_directional_integral (μ := μ) hD hf hc ht hg₁ v
  obtain ⟨hi₂, hz₂⟩ := localized_directional_integral (μ := μ) hD hf hc ht hg₂ w
  obtain ⟨hi₃, hz₃⟩ := localized_directional_integral (μ := μ) hD hf hc ht hg₃ t
  have heq : EqOn (fun z => fderiv ℝ f z v * g₁ z + fderiv ℝ f z w * g₂ z +
      fderiv ℝ f z t * g₃ z)
      (fun z => fderiv ℝ (fun x => f x * g₁ x) z v +
        fderiv ℝ (fun x => f x * g₂ x) z w +
        fderiv ℝ (fun x => f x * g₃ x) z t) D := by
    intro z hz
    have hfd := hf.differentiable (by norm_num) z
    have hd₁ := (hg₁.differentiableOn (by norm_num) z hz).differentiableAt (hD.mem_nhds hz)
    have hd₂ := (hg₂.differentiableOn (by norm_num) z hz).differentiableAt (hD.mem_nhds hz)
    have hd₃ := (hg₃.differentiableOn (by norm_num) z hz).differentiableAt (hD.mem_nhds hz)
    dsimp only
    rw [fderiv_fun_mul hfd hd₁, fderiv_fun_mul hfd hd₂, fderiv_fun_mul hfd hd₃]
    simp
    have hh := h z hz v w t
    change fderiv ℝ g₁ z v + fderiv ℝ g₂ z w + fderiv ℝ g₃ z t = 0 at hh
    nlinarith [mul_eq_zero_of_right (f z) hh]
  unfold exteriorTest
  calc
    _ = ∫ z in D, (fderiv ℝ (fun x => f x * g₁ x) z v +
        fderiv ℝ (fun x => f x * g₂ x) z w +
        fderiv ℝ (fun x => f x * g₃ x) z t) ∂μ := setIntegral_congr_fun hD.measurableSet heq
    _ = _ := by
      change (∫ z in D, ((fun z => fderiv ℝ (fun x => f x * g₁ x) z v) +
        (fun z => fderiv ℝ (fun x => f x * g₂ x) z w) +
        (fun z => fderiv ℝ (fun x => f x * g₃ x) z t)) z ∂μ) = 0
      rw [integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂, hz₁, hz₂, hz₃]
      simp

end KahlerExtension
