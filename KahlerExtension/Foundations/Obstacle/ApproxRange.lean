module

public import KahlerExtension.Foundations.Obstacle.AverageSign
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Unit tests preserving the inner core

A compact subset of the interior of the zero set remains
outside the support after sufficiently small smoothing. The
lower bound on the sphere in Lemma 2.2 is preserved.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F : Set E} {s : ℝ} {u : E → ℝ} {p : E} {r : ℝ} {k : E → ℝ}

/-- Let `u ≥ 0` be continuous and plurisubharmonic on the whole space, with `u ≤ 1` on
`closedBall p r` and `u ≥ 1/2` on the sphere of radius `s < r`, and let `F` be a compact set
disjoint from the support of `u`. For all sufficiently small `d > 0` the average
`dilatedAverage (complexVolume E) k d u` is a smooth test with values in `[0, 1]` and nonnegative
Levi form on `closedBall p s`, is still at least `1/2` on the sphere, and has support disjoint
from `F`. -/
theorem dilatedAverage_test (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (h1 : ∀ z ∈ closedBall p r, u z ≤ 1) (hs : s < r)
    (hbd : ∀ z ∈ sphere p s, 1 / 2 ≤ u z) (hF : IsCompact F)
    (hzero : ∀ z ∈ F, z ∉ tsupport u)
    (hk : IsAverageKernel (complexVolume E) 1 k) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      IsUnitLeviTest (closedBall p s) (dilatedAverage (complexVolume E) k d u) ∧
      (∀ z ∈ sphere p s, 1 / 2 ≤ dilatedAverage (complexVolume E) k d u z) ∧
      (∀ z ∈ F, z ∉ tsupport (dilatedAverage (complexVolume E) k d u)) := by
  obtain ⟨ε, hε, hεF⟩ := hF.exists_thickening_subset_open
    (isClosed_tsupport u).isOpen_compl (fun z hz => hzero z hz)
  have hδ : 0 < min (r - s) (ε / 2) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with d hd hdsmall
  have hd0 : 0 < d := hd
  have hdr : d < r - s := lt_of_lt_of_le hdsmall (min_le_left _ _)
  have hdε : d < ε / 2 := lt_of_lt_of_le hdsmall (min_le_right _ _)
  have hrange (z : E) (hz : z ∈ closedBall p s) :
      dilatedAverage (complexVolume E) k d u z ∈ Icc (0 : ℝ) 1 := by
    let v : E → ℝ := fun y => u (z + d • y)
    have hv : Continuous v := hu.comp (continuous_const.add (continuous_const.smul continuous_id))
    have hb (y : E) (hy : y ∈ closedBall (0 : E) 1) : v y ∈ Icc (0 : ℝ) 1 := by
      have hyn : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
      have hsmul : ‖d • y‖ ≤ d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd0]
        nlinarith
      have hz' : dist z p ≤ s := hz
      have htri := dist_triangle (z + d • y) z p
      have hzR : z + d • y ∈ closedBall p r := by
        change dist (z + d • y) p ≤ r
        have heq : dist (z + d • y) z = ‖d • y‖ := by simp [dist_eq_norm]
        rw [heq] at htri
        linarith
      exact ⟨h0 _, h1 _ hzR⟩
    have hh := slide_range (μ := complexVolume E) hv.locallyIntegrable hk.2.1.continuous hk.2.2.1
      hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hb
    simpa [v, ← dilatedAverage_center] using hh
  have hvanish (z : E) (hz : z ∈ F) : z ∉ tsupport (dilatedAverage (complexVolume E) k d u) := by
    have hz0 : ∀ y ∈ ball z (ε / 2), dilatedAverage (complexVolume E) k d u y = 0 := by
      intro y hy
      unfold dilatedAverage
      apply integral_eq_zero_of_ae
      filter_upwards with t
      change u (y - d • t) * k t = 0
      by_cases ht : t ∈ tsupport k
      · have htn : ‖t‖ ≤ 1 := by
          have hh := hk.2.2.2.1 ht
          simpa [mem_closedBall, dist_zero_right] using hh
        have hdt : ‖d • t‖ ≤ d := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd0]
          nlinarith
        have hyz : dist y z < ε / 2 := hy
        have htri := dist_triangle (y - d • t) y z
        have hdist : dist (y - d • t) y = ‖d • t‖ := by simp
        rw [hdist] at htri
        have hnear : y - d • t ∈ thickening ε F := mem_thickening_iff.mpr ⟨z, hz, by linarith⟩
        have hzero' := image_eq_zero_of_notMem_tsupport (hεF hnear)
        rw [hzero', zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
    have hneigh : ∀ᶠ y in 𝓝 z, dilatedAverage (complexVolume E) k d u y = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show 0 < ε / 2 by positivity))] with y hy
      exact hz0 y hy
    exact notMem_tsupport_iff_eventuallyEq.mpr hneigh
  refine ⟨⟨dilatedAverage_contDiff hu hk hd0, ?_⟩, ?_, hvanish⟩
  · intro z hz
    exact ⟨hrange z hz, (dilatedAverage_lower hu hp h0 hk hd0 z).2⟩
  · intro z hz
    exact (hbd z hz).trans (dilatedAverage_lower hu hp h0 hk hd0 z).1

end KahlerExtension
