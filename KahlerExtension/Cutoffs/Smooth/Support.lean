module

public import KahlerExtension.Foundations.Averages.Mollify

/-!
# Support of a smoothed cutoff

For Lemma 3.1(a), a kernel of radius r enlarges the original support by
at most r. The open ball of twice that radius is convenient below.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped Pointwise

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
  {f k : E → ℝ} {K : Set E} {r : ℝ}

/-- If the kernel is supported in the r-ball about 0 and the closed support of f lies in K, every
point of the closed support of the average of f is within distance 2r of a point of K. -/
theorem tsupport_smoothAverage_near (hs : Function.support k ⊆ ball (0 : E) r)
    (hr : 0 < r) (hf : tsupport f ⊆ K) {x : E} (hx : x ∈ tsupport (smoothAverage μ k f)) :
    ∃ p ∈ K, x ∈ ball p (2 * r) := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hx r hr
  have hz0 : smoothAverage μ k f z ≠ 0 := hz
  have hex : ∃ y, k y * f (z - y) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz0
    unfold smoothAverage
    simp [hn]
  obtain ⟨y, hy⟩ := hex
  have hky : k y ≠ 0 := (mul_ne_zero_iff.mp hy).1
  have hfy : f (z - y) ≠ 0 := (mul_ne_zero_iff.mp hy).2
  have hyr : ‖y‖ < r := by
    have hh := hs hky
    simpa [mem_ball, dist_zero_right] using hh
  refine ⟨z - y, hf (subset_closure hfy), ?_⟩
  change dist x (z - y) < 2 * r
  have ht := dist_triangle x z (z - y)
  have he : dist z (z - y) = ‖y‖ := by simp
  rw [he] at ht
  linarith

/-- If the kernel is supported in a ball about 0 and the closed support of f lies in a compact
set, the average of f has compact support. -/
theorem compact_smoothAverage [ProperSpace E] (hs : Function.support k ⊆ ball (0 : E) r)
    (hr : 0 < r) (hf : tsupport f ⊆ K) (hK : IsCompact K) :
    HasCompactSupport (smoothAverage μ k f) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_tsupport _, ?_⟩
  apply hK.isBounded.thickening.subset
  intro x hx
  obtain ⟨p, hp, hxp⟩ := tsupport_smoothAverage_near hs hr hf hx
  exact mem_thickening_iff.mpr ⟨p, hp, hxp⟩

end KahlerExtension
