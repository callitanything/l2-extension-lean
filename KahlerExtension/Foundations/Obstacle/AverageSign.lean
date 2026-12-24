module

public import KahlerExtension.Foundations.Obstacle.SlideSign
public import KahlerExtension.Foundations.Obstacle.AveragePull

/-!
# Lower bounds after dilation

For Lemma 2.2, the scaled average dominates the original
plurisubharmonic function and has nonnegative Levi form.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {d : ℝ} {k : E → ℝ}

/-- For a nonnegative continuous plurisubharmonic function `u` on the whole space, the average at
any scale `d > 0` is at least `u` at every point and has nonnegative Levi form there. -/
theorem dilatedAverage_lower (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hk : IsAverageKernel (complexVolume E) 1 k) (hd : 0 < d) (x : E) :
    u x ≤ dilatedAverage (complexVolume E) k d u x ∧
      ∀ v, 0 ≤ leviValue (dilatedAverage (complexVolume E) k d u) x v := by
  let g : E → ℝ := fun z => u (x + d • z)
  have hg : Continuous g := hu.comp (by fun_prop)
  have hg0 : ∀ z, 0 ≤ g z := fun z => h0 _
  have hpsh : IsPSHOn (fun z => (g z : EReal)) univ := by
    simpa [g] using hp.affine x ((d : ℂ) • ContinuousLinearMap.id ℂ E)
  constructor
  · let : ProperSpace E := FiniteDimensional.proper ℂ E
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
      hg.continuousOn
    have hb : ∀ z ∈ ball (0 : E) 2, g z ∈ Icc (0 : ℝ) M := by
      intro z hz
      refine ⟨hg0 z, (le_abs_self _).trans ?_⟩
      simpa only [Real.norm_eq_abs] using hM z (ball_subset_closedBall hz)
    obtain ⟨hr, hks, hkc, hs, hn, hi, hrot⟩ := hk
    have hl := le_slide isOpen_ball (hpsh.mono (subset_univ _)) hg.measurable hb hks hkc
      hs hn hi hrot hr (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    unfold g at hl
    rw [← dilatedAverage_center] at hl
    simpa using hl
  · intro v
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd)
    rw [dilatedAverage_levi hu hk hd]
    exact slide_levi_nonneg_of_global hg hpsh hg0 hk v

end KahlerExtension
