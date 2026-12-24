module

public import KahlerExtension.Foundations.Plurisubharmonic.Circle
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Holomorphic means for normalized Haar measure on the circle

Use the one-variable mean value theorem averaged over a second phase.
This supplies the mean identity on a complex line with the same measure
used for plurisubharmonicity in Lemmas 2.3 and 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Real Metric

namespace KahlerExtension

/-- For a function holomorphic on the closed unit disc, the mean over the unit circle with respect
to `circleLaw` is the value at the origin. -/
theorem circleLaw_holomorphic_mean {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1)) :
    (∫ a : Circle, f (a : ℂ) ∂circleLaw) = f 0 := by
  let S : Set ℝ := Icc 0 (2 * π)
  let F : ℝ → Circle → ℂ := fun θ a => f (circleMap 0 1 θ * (a : ℂ))
  have hmap : Continuous (fun p : ℝ × Circle => circleMap 0 1 p.1 * (p.2 : ℂ)) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × Circle => circleMap 0 1 p.1 * (p.2 : ℂ))
      (S ×ˢ univ) (closedBall 0 1) := by
    intro p hp
    simp [mem_closedBall, dist_zero_right, norm_circleMap_zero]
  have hcont : ContinuousOn (Function.uncurry F) (S ×ˢ univ) :=
    hf.continuousOn.comp hmap.continuousOn hmaps
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 (2 * π))).prod circleLaw) := by
    have hi := (hcont.integrableOn_compact (μ := volume.prod circleLaw) (isCompact_Icc.prod isCompact_univ)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl : (univ : Set Circle) ⊆ univ))
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hi
  have hθ (θ : ℝ) : (∫ a : Circle, F θ a ∂circleLaw) = ∫ a : Circle, f (a : ℂ) ∂circleLaw := by
    let c : Circle := ⟨circleMap 0 1 θ, by
      simp [Submonoid.unitSphere, norm_circleMap_zero]⟩
    change (∫ a : Circle, f ((c * a : Circle) : ℂ) ∂circleLaw) = _
    unfold circleLaw
    exact integral_mul_left_eq_self (fun a : Circle => f (a : ℂ)) c
  have ha (a : Circle) : (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), F θ a) = f 0 := by
    have hf' : DifferentiableOn ℂ (fun z : ℂ => f (z * (a : ℂ))) (closedBall 0 1) := by
      apply hf.comp (by fun_prop)
      intro z hz
      have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      simpa [mem_closedBall, dist_zero_right, norm_mul] using hz'
    have hf'' : DifferentiableOn ℂ (fun z : ℂ => f (z * (a : ℂ))) (closure (ball 0 1)) := by
      simpa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hf'
    have hdc : DiffContOnCl ℂ (fun z : ℂ => f (z * (a : ℂ))) (ball (0 : ℂ) |(1 : ℝ)|) := by
      simpa using hf''.diffContOnCl
    have hmean := hdc.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hmean
    simpa [F] using hmean
  have hswap := integral_integral_swap hint
  have heq : (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), ∫ a, F θ a ∂circleLaw) =
      ∫ a : Circle, (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), F θ a) ∂circleLaw := by
    rw [hswap, integral_smul]
  simp_rw [hθ] at heq
  simp_rw [ha] at heq
  have hconst (c : ℂ) : (2 * π)⁻¹ • (∫ θ in Ioc 0 (2 * π), c) = c := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact Real.circleAverage_const c 0 1
  rw [hconst] at heq
  simpa using heq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E} {f : E → ℂ}

/-- If `f` is holomorphic on `D` and the closed disc `x + a v`, `‖a‖ ≤ 1`, lies in `D`, then the
mean of `f` over the boundary circle of the disc is `f x`. -/
theorem line_holomorphic_mean (hf : DifferentiableOn ℂ f D) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D) :
    (∫ a : Circle, f (x + (a : ℂ) • v) ∂circleLaw) = f x := by
  have hcomp : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (closedBall 0 1) := by
    apply hf.comp (by fun_prop)
    intro z hz
    exact hd z (by simpa [mem_closedBall, dist_zero_right] using hz)
  simpa using circleLaw_holomorphic_mean hcomp

end KahlerExtension
