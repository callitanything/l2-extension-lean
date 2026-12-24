module

public import KahlerExtension.Foundations.Averages.SlideInf
public import KahlerExtension.Foundations.Averages.SmoothAverages
public import KahlerExtension.Foundations.Plurisubharmonic.Congr

/-!
# A plurisubharmonic representative across the defect

The representative in Lemma 3.4(b) has the original values at
every point of the open set on which the input was plurisubharmonic.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {u : E → ℝ} {p : E} {R : ℝ}

/-- Let u be a nonnegative measurable function, integrable on the ball of radius 4R about `p`, with
nonnegative Levi form there in the sense of distributions. Let u be plurisubharmonic on an open set
`D`. Then there is a plurisubharmonic function on the ball of radius `R` about `p` that equals u at
every point of this ball in `D`. -/
theorem HasWeakLevi.representative (h : HasWeakLevi (ball p (4 * R)) u)
    (hR : 0 < R) (hi : IntegrableOn u (ball p (4 * R)) (complexVolume E))
    (hm : Measurable u) (h0 : ∀ z, 0 ≤ u z)
    (hD : IsOpen D) (hu : IsPSHOn (fun z => (u z : EReal)) D) :
    ∃ ψ : E → EReal, IsPSHOn ψ (ball p R) ∧
      EqOn ψ (fun z => (u z : EReal)) (ball p R ∩ D) := by
  let a : E → ℝ := (ball p (4 * R)).indicator u
  have haI : Integrable a (complexVolume E) := (integrable_indicator_iff measurableSet_ball).2 hi
  have ham : Measurable a := hm.indicator measurableSet_ball
  have ha0 : ∀ z, 0 ≤ a z := by
    intro z
    by_cases hz : z ∈ ball p (4 * R)
    · simpa [a, hz] using h0 z
    · simp [a, hz]
  have haWeak : HasWeakLevi (ball p (4 * R)) a := h.indicator
  have haPSH : IsPSHOn (fun z => (a z : EReal)) (D ∩ ball p (4 * R)) := by
    apply (hu.mono inter_subset_left).congr
    intro z hz
    simp [a, hz.2]
  obtain ⟨ρ, K, hr, hK⟩ := kernel_family (complexVolume E) hR
  have havg : ∀ n, IsPSHOn (fun z => (slide (complexVolume E) a (K n) z : EReal))
      (ball p (2 * R)) := haWeak.smooth_averages haI.locallyIntegrable hK
  obtain ⟨hpsh, hlim⟩ := slide_inf haI.locallyIntegrable ha0 hK havg hr
  refine ⟨fun z => ⨅ n, (slide (complexVolume E) a (K n) z : EReal), hpsh, ?_⟩
  intro z hz
  have hz4 : z ∈ ball p (4 * R) := (ball_subset_ball (by linarith : R ≤ 4 * R)) hz.1
  have hzU : z ∈ D ∩ ball p (4 * R) := ⟨hz.2, hz4⟩
  have hrval := slide_limit_psh (μ := complexVolume E) haI.locallyIntegrable ham ha0
    (hD.inter isOpen_ball) haPSH hr (fun n => (hK n).2) hzU
  have hereal := continuous_coe_real_ereal.continuousAt.tendsto.comp hrval
  have heq := tendsto_nhds_unique (hlim z hz.1) hereal
  simpa [a, hz4] using heq

end KahlerExtension
