module

public import KahlerExtension.Cutoffs.Smooth.Defs
public import KahlerExtension.Foundations.Current.Grad

/-!
# Dirichlet integrals of smooth cutoffs

For Lemma 3.1(b) estimate the square of the real gradient on the open
set using (2.2), (2.3) and (3.1). Off the open set the gradient vanishes.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E} {m n : ℕ} {χ : E → ℝ}

/-- At a point of D the squared real gradient of a cutoff of index n is at most 2
`dirichletConstant m` 4⁻ⁿ times the trace density of the form in an orthonormal basis of m
vectors. -/
theorem IsSmoothCutoff.norm_gradient_sq_le (h : IsSmoothCutoff D A n χ)
    (b : OrthonormalBasis (Fin m) ℂ E) {x : E} (hx : x ∈ D) :
    ‖realGradient χ x‖ ^ 2 ≤
      2 * dirichletConstant m * ((4 : ℝ) ^ n)⁻¹ * traceDensity b (formValue ∘ A) x := by
  have hsum : dirichletDensity b χ x ≤ 4 * ((4 : ℝ) ^ n)⁻¹ * ∑ j, formValue (A x) (b j) := by
    unfold dirichletDensity
    calc
      _ ≤ ∑ j, (4 * ((4 : ℝ) ^ n)⁻¹ * formValue (A x) (b j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := h.2.2.2.2 x hx (b j)
        rw [normSq_dzPart] at hh
        linarith
      _ = _ := by rw [Finset.mul_sum]
  have hc := dirichletConstant_mul m
  rw [← dirichletDensity_eq_norm_sq b χ x]
  calc
    _ ≤ _ := hsum
    _ = 2 * dirichletConstant m * ((4 : ℝ) ^ n)⁻¹ * traceDensity b (formValue ∘ A) x := by
      unfold traceDensity
      dsimp only [Function.comp_apply]
      calc
        _ = 2 * (dirichletConstant m * (2 ^ m * ((m - 1).factorial : ℝ))) * ((4 : ℝ) ^ n)⁻¹ * ∑ j, formValue (A x) (b j) := by rw [hc]; ring
        _ = _ := by ring

variable [MeasurableSpace E] {μ : Measure E} {B : Set E}

/-- The integral over B of the squared real gradient of a cutoff of index n is at most 2
`dirichletConstant m` 4⁻ⁿ times the trace mass of the form on B ∩ D. -/
theorem IsSmoothCutoff.gradient_integral_le (h : IsSmoothCutoff D A n χ)
    (b : OrthonormalBasis (Fin m) ℂ E) (hD : MeasurableSet D) :
    (∫⁻ x in B, ENNReal.ofReal (‖realGradient χ x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * dirichletConstant m * ((4 : ℝ) ^ n)⁻¹) *
        ∫⁻ x in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ := by
  let c : ℝ := 2 * dirichletConstant m * ((4 : ℝ) ^ n)⁻¹
  have hc : 0 ≤ c := by dsimp [c, dirichletConstant]; positivity
  have hout (x : E) (hx : x ∉ D) : ENNReal.ofReal (‖realGradient χ x‖ ^ 2) = 0 := by
    have hnot : x ∉ tsupport χ := fun hxs => hx (h.2.2.1 hxs)
    have hf := fderiv_of_notMem_tsupport ℝ hnot
    rw [← dirichletDensity_eq_norm_sq b χ x]
    simp [dirichletDensity, hf]
  calc
    _ ≤ ∫⁻ x in B, D.indicator (fun y => ENNReal.ofReal c * ENNReal.ofReal (traceDensity b (formValue ∘ A) y)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ D
      · simp only [indicator_of_mem hx]
        exact (ENNReal.ofReal_le_ofReal (h.norm_gradient_sq_le b hx)).trans_eq (ENNReal.ofReal_mul hc)
      · simp [hx, hout x hx]
    _ = ∫⁻ x in B ∩ D, ENNReal.ofReal c * ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ := by
      rw [lintegral_indicator hD, Measure.restrict_restrict hD, inter_comm D B]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- If the form has finite trace mass on B ∩ D, the integrals over B of the squared real
gradients of any sequence of cutoffs, the j-th of index j, tend to zero. -/
theorem smooth_gradient_tendsto_zero {u : ℕ → E → ℝ} (hu : ∀ j, IsSmoothCutoff D A j (u j))
    (b : OrthonormalBasis (Fin m) ℂ E) (hD : MeasurableSet D)
    (hm : (∫⁻ x in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ) < ∞) :
    Tendsto (fun j => ∫⁻ x in B, ENNReal.ofReal (‖realGradient (u j) x‖ ^ 2) ∂μ)
      atTop (𝓝 0) := by
  let T : ℝ≥0∞ := ∫⁻ x in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ
  have hreal : Tendsto (fun j : ℕ => 2 * dirichletConstant m * ((4 : ℝ) ^ j)⁻¹) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 4⁻¹ by norm_num) (show (4 : ℝ)⁻¹ < 1 by norm_num)
    simpa [inv_pow] using hh.const_mul (2 * dirichletConstant m)
  have hcoeff := ENNReal.tendsto_ofReal hreal
  have hmul : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * dirichletConstant m * ((4 : ℝ) ^ j)⁻¹) * T) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hcoeff (Or.inr (ne_of_lt hm)) tendsto_const_nhds (Or.inr (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
  · intro j
    exact bot_le
  · intro j
    exact (hu j).gradient_integral_le b hD

end KahlerExtension
