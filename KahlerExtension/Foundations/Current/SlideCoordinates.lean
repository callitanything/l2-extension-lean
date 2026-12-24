module

public import KahlerExtension.Foundations.Current.SmoothExchange

/-!
# Linear coordinates of a vector of smoothed coefficients

Integration of a finite vector of scalar coefficients against a
smooth compact kernel commutes with each linear test. This is
used in the finite mass argument in Theorem 1.2(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {k : E → ℝ}

/-- A real linear functional applied to the vector of convolutions of finitely many integrable
functions is the convolution of the corresponding linear combination. -/
theorem slide_coordinates {n : ℕ} {v : Fin n → E → ℝ}
    (hi : ∀ i, Integrable (v i) μ) (hkc : HasCompactSupport k) (hk : Continuous k)
    (L : (Fin n → ℝ) →L[ℝ] ℝ) (x : E) :
    L (fun i => slide μ (v i) k x) =
      slide μ (fun z => L (fun i => v i z)) k x := by
  let F : E → (Fin n → ℝ) := fun z i => v i z * k (x - z)
  have hF : Integrable F μ := by
    have hcomp (i : Fin n) : Integrable (fun z => F z i) μ := by
      change ConvolutionExistsAt (v i) k x (ContinuousLinearMap.lsmul ℝ ℝ) μ
      exact hkc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) (hi i).locallyIntegrable hk x
    have hh : Integrable (fun z => ∑ i, (F z i) • Pi.single i (1 : ℝ)) μ :=
      integrable_finsetSum _ (fun i _ => (hcomp i).smul_const _)
    convert hh using 1
    funext z i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  have he : (∫ z, F z ∂μ) = fun i => slide μ (v i) k x := by
    funext i
    have hh := (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).integral_comp_comm hF
    simpa [slide, F] using hh.symm
  rw [← he, ← L.integral_comp_comm hF]
  unfold slide
  apply integral_congr_ae
  filter_upwards with z
  have hvec : F z = k (x - z) • (fun i => v i z) := by
    funext i
    simp [F, smul_eq_mul, mul_comm]
  rw [hvec, map_smul]
  simp [smul_eq_mul, mul_comm]

end KahlerExtension
