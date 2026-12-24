module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Circular averaging inside a weighted integral

At each displacement y, take the circle average of the restriction of the
holomorphic function to the line through x with direction y. In the local
regularity proof for Lemma 3.1(b) of the manuscript, the outer integral will
also be invariant under this rotation.
-/

public section

open MeasureTheory Set Filter Topology Metric Real

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℂ} {k : E → ℝ}
  {x : E} {r : ℝ}

/-- Let `k` be a continuous real kernel supported in the closed ball of radius `r` about the
origin, and let `u` be holomorphic on `closedBall x r`. The average over the unit circle in `a` of
the integrals `∫ k y u (x - a y)` is `u x` times the integral of `k`. -/
theorem circleAverage_integral_rotate
    (hk : Continuous k) (hs : tsupport k ⊆ closedBall (0 : E) r)
    (hu : DifferentiableOn ℂ u (closedBall x r)) :
    Real.circleAverage (fun a : ℂ => ∫ y, k y • u (x - a • y) ∂μ) 0 1 =
      (∫ y, k y ∂μ) • u x := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let S : Set ℝ := Icc 0 (2 * π)
  let T : Set E := closedBall 0 r
  let F : ℝ → E → ℂ := fun θ y => k y • u (x - circleMap 0 1 θ • y)
  have hT : IsCompact T := isCompact_closedBall 0 r
  have hS : IsCompact S := isCompact_Icc
  have hφ : Continuous (fun p : ℝ × E => x - circleMap 0 1 p.1 • p.2) := by fun_prop
  have hmap : MapsTo (fun p : ℝ × E => x - circleMap 0 1 p.1 • p.2)
      (S ×ˢ T) (closedBall x r) := by
    intro p hp
    have hy : ‖p.2‖ ≤ r := by simpa [T, mem_closedBall, dist_zero_right] using hp.2
    rw [mem_closedBall, dist_eq_norm]
    simpa [norm_smul, norm_circleMap_zero] using hy
  have hcont : ContinuousOn (Function.uncurry F) (S ×ˢ T) := by
    apply (hk.comp continuous_snd).continuousOn.smul
    exact hu.continuousOn.comp hφ.continuousOn hmap
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 (2 * π))).prod (μ.restrict T)) := by
    have h := (hcont.integrableOn_compact (μ := volume.prod μ) (hS.prod hT)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl : T ⊆ T))
    simpa only [IntegrableOn, Measure.prod_restrict] using h
  have hzero (θ : ℝ) (y : E) (hy : y ∉ T) : F θ y = 0 := by
    have hky : k y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    simp [F, hky]
  have hmean (y : E) (hy : y ∈ T) :
      Real.circleAverage (fun a : ℂ => u (x - a • y)) 0 1 = u x := by
    have hy' : ‖y‖ ≤ r := by simpa [T, mem_closedBall, dist_zero_right] using hy
    have hd : DifferentiableOn ℂ (fun a : ℂ => u (x - a • y)) (closedBall 0 1) := by
      apply hu.comp (by fun_prop)
      intro z hz
      have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [mem_closedBall, dist_eq_norm]
      have : ‖z‖ * ‖y‖ ≤ r := (mul_le_of_le_one_left (norm_nonneg y) hz').trans hy'
      simpa [norm_smul] using this
    have hd' : DifferentiableOn ℂ (fun a : ℂ => u (x - a • y))
        (closure (ball (0 : ℂ) 1)) := by
      simpa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hd
    have hdc : DiffContOnCl ℂ (fun a : ℂ => u (x - a • y))
        (ball (0 : ℂ) |(1 : ℝ)|) := by simpa using hd'.diffContOnCl
    simpa using hdc.circleAverage
  have hrestrict (θ : ℝ) : (∫ y, F θ y ∂μ) = ∫ y in T, F θ y ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero θ)).symm
  have hswap := integral_integral_swap hint
  have hinner (y : E) (hy : y ∈ T) :
      (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), F θ y) = k y • u x := by
    have hm := hmean y hy
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hm
    change (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), k y • u (x - circleMap 0 1 θ • y)) = _
    rw [integral_smul, smul_comm, hm]
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  change (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), ∫ y, F θ y ∂μ) = _
  simp_rw [hrestrict]
  rw [hswap, ← integral_smul]
  calc
    _ = ∫ y in T, k y • u x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
      exact hinner y hy
    _ = (∫ y, k y ∂μ) • u x := by
      rw [integral_smul_const]
      congr 1
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))

end KahlerExtension
