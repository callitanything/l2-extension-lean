module

public import OTConverse.Sections.Removal.SliceWeak
public import KahlerExtension.Foundations.Weak.Equation

/-!
# Weak removal by complex-line slicing

For each direction, use orthogonal coordinates and integrate the planar weak equation in the
transverse variable. A slice missing the original domain contributes zero to the integral.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal InnerProductSpace ContDiff

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G : Set E}

/-- A compact test has vanishing weak integral in every direction belonging to a complex line. -/
theorem line_defects_weak_integral (h : LineDefects D G) (hD : IsOpen D)
    {x : E} {r : ℝ} (hr : 0 < r) (hBG : ball x r ⊆ G)
    {f ψ : E → ℂ} (hf : DifferentiableOn ℂ f (ball x r ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume E) D (ball x r) f)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ ball x r)
    (L : ℂ →ₗᵢ[ℂ] E) (c : ℂ) :
    (∫ z, (ball x r ∩ D).indicator f z * barD ψ z (L c) ∂complexVolume E) = 0 := by
  obtain ⟨s, hs, hsr, hψs⟩ := compact_inside_smaller_ball hr hψc hψB
  let C := closedBall x s
  have hC : IsCompact C := isCompact_closedBall x s
  have hCB : C ⊆ ball x r := closedBall_subset_ball hsr
  let P := L.range
  let T : ↥(Pᗮ) × ℂ → E := fun z => (z.1 : E) + L z.2
  let F : E → ℂ := (ball x r ∩ D).indicator (fun z => f z * barD ψ z (L c))
  have hfi : Integrable (fun z => f z * barD ψ z (L c))
      ((complexVolume E).restrict (ball x r ∩ D)) :=
    hi.integrable_mul_barD hD hf.continuousOn hψ hψc hψB (L c)
  have hF : Integrable F (complexVolume E) :=
    (integrable_indicator_iff (isOpen_ball.inter hD).measurableSet).2 hfi
  have hT : MeasurePreserving T ((complexVolume ↥(Pᗮ)).prod (complexVolume ℂ)) (complexVolume E) :=
    complex_line_slicing_preserving L
  have hprod : Integrable (F ∘ T) ((complexVolume ↥(Pᗮ)).prod (complexVolume ℂ)) :=
    hT.integrable_comp_of_integrable hF
  have hae := square_integrable_line_slices L hC hCB hD hf hi
  have hslice : ∀ᵐ y : ↥(Pᗮ) ∂complexVolume ↥(Pᗮ),
      (∫ t : ℂ, F (T (y, t)) ∂complexVolume ℂ) = 0 := by
    filter_upwards [hae] with y hy
    have hh := line_slice_weak_integral h hD hsr hBG L (y : E) hf hψ hψc hψs hy c
    convert hh using 1
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : T (y, t) ∈ ball x r ∩ D <;> simp [F, T, sectionMap, ht]
  have heq : (fun z => (ball x r ∩ D).indicator f z * barD ψ z (L c)) = F := by
    funext z
    by_cases hz : z ∈ ball x r ∩ D <;> simp [F, hz]
  rw [heq]
  calc
    (∫ z, F z ∂complexVolume E) =
        ∫ z, F (T z) ∂((complexVolume ↥(Pᗮ)).prod (complexVolume ℂ)) := by
      have hm := hF.aestronglyMeasurable
      rw [← hT.map_eq] at hm ⊢
      exact integral_map hT.measurable.aemeasurable hm
    _ = ∫ y : ↥(Pᗮ), ∫ t : ℂ, F (T (y, t)) ∂complexVolume ℂ ∂complexVolume ↥(Pᗮ) :=
      integral_prod (F ∘ T) hprod
    _ = 0 := integral_eq_zero_of_ae hslice

/-- On a reached ball, line defects imply the weak Cauchy–Riemann equation for the extension by
zero of every locally square-integrable holomorphic function. -/
theorem line_defects_weakCR_ball (h : LineDefects D G) (hD : IsOpen D)
    {x : E} {r : ℝ} (hBG : ball x r ⊆ G) (hne : (ball x r ∩ D).Nonempty)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f (ball x r ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume E) D (ball x r) f) :
    WeakCR (complexVolume E) (ball x r) ((ball x r ∩ D).indicator f) := by
  have hr : 0 < r := by
    obtain ⟨z, hz, _⟩ := hne
    exact lt_of_le_of_lt dist_nonneg hz
  refine ⟨hi.locallyIntegrableOn_indicator hD isOpen_ball hf.continuousOn, ?_⟩
  intro ψ hψ hψc hψB v
  by_cases hv : v = 0
  · subst v
    simp [barD]
  · have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let e : E := (‖v‖⁻¹ : ℝ) • v
    have he : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hvnorm]
    let L : ℂ →ₗᵢ[ℂ] E := ⟨(ContinuousLinearMap.toSpanSingleton ℂ e).toLinearMap, by
      intro t
      change ‖t • e‖ = ‖t‖
      rw [norm_smul, he, mul_one]⟩
    have hLv : L (‖v‖ : ℂ) = v := by
      change (‖v‖ : ℂ) • ((‖v‖⁻¹ : ℝ) • v) = v
      calc
        (‖v‖ : ℂ) • ((‖v‖⁻¹ : ℝ) • v) = (‖v‖ : ℝ) • ((‖v‖⁻¹ : ℝ) • v) :=
          (RCLike.real_smul_eq_coe_smul (K := ℂ) ‖v‖ ((‖v‖⁻¹ : ℝ) • v)).symm
        _ = v := by rw [smul_smul, mul_inv_cancel₀ hvnorm, one_smul]
    simpa only [hLv] using line_defects_weak_integral h hD hr hBG hf hi hψ hψc hψB L (‖v‖ : ℂ)

end OTConverse
