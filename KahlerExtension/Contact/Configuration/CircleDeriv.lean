module

public import KahlerExtension.Contact.Configuration.CircleBound
public import KahlerExtension.Contact.Configuration.CircleMeas

/-!
# Differentiating with respect to a scalar parameter

This is the parameter argument for the variant of Lemma 5.6 with exterior division.
Holomorphic dependence is required only along individual parameter discs.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology

namespace KahlerExtension

variable {S : Set ℂ} {F : ℂ → ℂ → ℂ}

/-- Let F(w, z) be continuous for w in the open set `S` and z on the unit circle, and holomorphic
in w for each fixed z. Then the contour integral of F(w, z) dz over the unit circle is a
holomorphic function of w on `S`. -/
theorem circle_parameter_differentiable (hS : IsOpen S)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ sphere (0 : ℂ) 1))
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => F w z) S) :
    DifferentiableOn ℂ (fun w => ∮ z in C(0, 1), F w z) S := by
  intro s hs
  have hsn : S ∈ 𝓝 s := hS.mem_nhds hs
  obtain ⟨U, hU, hUS, B, hbound⟩ := circle_parameter_bound hsn hc hd
  have hcont (w : ℂ) (hw : w ∈ S) : ContinuousOn (F w) (sphere (0 : ℂ) 1) := by
    apply hc.comp (continuousOn_const.prodMk continuousOn_id)
    intro z hz
    exact ⟨hw, hz⟩
  have hmeas : ∀ᶠ w in 𝓝 s, AEStronglyMeasurable
      (fun θ : ℝ => F w (circleMap 0 1 θ))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    filter_upwards [hsn] with w hw
    exact ((hcont w hw).comp_continuous (continuous_circleMap 0 1)
      (fun θ => circleMap_mem_sphere 0 (by norm_num) θ)).aestronglyMeasurable
  have hdermeas : AEStronglyMeasurable (fun θ : ℝ => deriv (fun t => F t (circleMap 0 1 θ)) s)
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    (circle_parameter_measurable hsn hc hd).aestronglyMeasurable
  have hdiff : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, ∀ w ∈ U,
      HasDerivAt (fun t => F t z) (deriv (fun t => F t z) w) w := by
    intro z hz w hw
    have hz' : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
    exact ((hd z hz').differentiableAt (hS.mem_nhds (hUS hw))).hasDerivAt
  have hb : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, ∀ w ∈ U,
      ‖deriv (fun t => F t z) w‖ ≤ (fun _ : ℂ => B) z := by
    intro z hz w hw
    exact hbound z (by simpa using hz) w hw
  exact (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le hU hmeas
    ((hcont s hs).circleIntegrable (by norm_num)) hdermeas hb
    (continuousOn_const.circleIntegrable (by norm_num)) hdiff).2.differentiableAt.differentiableWithinAt

end KahlerExtension
