module

public import Mathlib.Analysis.Calculus.ParametricCircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Measurability of the parameter derivative on the unit circle

For the variant of Lemma 5.6 with exterior division, a measurable limit of difference
quotients suffices.
Joint holomorphicity in the two variables is not needed.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology

namespace KahlerExtension

variable {S : Set ℂ} {F : ℂ → ℂ → ℂ} {s : ℂ}

/-- Let F(w, z) be continuous for w in a neighborhood `S` of `s` and z on the unit circle, and
holomorphic in w for each fixed z. Then the derivative of F in w at `s` is a strongly measurable
function of the angle that parametrizes the circle. -/
theorem circle_parameter_measurable (hs : S ∈ 𝓝 s)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ sphere (0 : ℂ) 1))
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => F w z) S) :
    StronglyMeasurable (fun θ : ℝ => deriv (fun t => F t (circleMap 0 1 θ)) s) := by
  classical
  let Q : ℂ → ℝ → ℂ := fun w θ => if w ∈ S then
    (w - s)⁻¹ * (F w (circleMap 0 1 θ) - F s (circleMap 0 1 θ)) else 0
  have hcircle (w : ℂ) (hw : w ∈ S) : Continuous (fun θ : ℝ => F w (circleMap 0 1 θ)) := by
    apply hc.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 1))
    intro θ
    exact ⟨hw, circleMap_mem_sphere 0 (by norm_num) θ⟩
  have hQ : ∀ w, StronglyMeasurable (Q w) := by
    intro w
    by_cases hw : w ∈ S
    · simp only [Q, ite_eq_left hw]
      exact (continuous_const.mul ((hcircle w hw).sub (hcircle s (mem_of_mem_nhds hs)))).stronglyMeasurable
    · simpa only [Q, ite_eq_right hw] using
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ => (0 : ℂ)))
  apply stronglyMeasurable_of_tendsto (𝓝[≠] s) hQ
  apply tendsto_pi_nhds.mpr
  intro θ
  have hz : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 (by norm_num) θ
  have hder : DifferentiableAt ℂ (fun t => F t (circleMap 0 1 θ)) s :=
    (hd _ hz).differentiableAt hs
  have hlim := hder.hasDerivAt.tendsto_slope
  apply hlim.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs] with w hw
  change w ∈ S at hw
  simp only [Q, ite_eq_left hw, slope_def_module, smul_eq_mul]

end KahlerExtension
