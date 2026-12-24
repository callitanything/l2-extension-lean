module

public import KahlerExtension.Cutoffs.DirichletIntegral.SlideDeriv

/-!
# Translating a compact test along a segment

Apply the same directional estimate at all centers of a segment.
The cost of translation in Lemma 3.4(b) is independent of the
scalar contraction used to bound the input.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N : Set E} {u : E → ℝ} {C r : ℝ} {k : E → ℝ} {x y : E}

/-- Let u be locally integrable with a directional bound on N in the direction x - y, and let k
be smooth with support in the closed r-ball about 0. If the closed r-balls along the segment from
y to x lie in N, the convolution ∫ u(z) k(· - z) at x exceeds its value at y by at most C (1 + ∫
k²). -/
theorem DirectionalBound.slide_bound
    (h : DirectionalBound N u (x - y) C) (hu : LocallyIntegrable u (complexVolume E))
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hs : tsupport k ⊆ closedBall (0 : E) r)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • (x - y)) r ⊆ N) :
    slide (complexVolume E) u k x ≤ slide (complexVolume E) u k y +
      C * (1 + ∫ z, k z ^ 2 ∂complexVolume E) := by
  let f : E → ℝ := slide (complexVolume E) u k
  let q : ℝ → ℝ := fun t => f (y + t • (x - y))
  let q' : ℝ → ℝ := fun t => fderiv ℝ f (y + t • (x - y)) (x - y)
  have hf : Differentiable ℝ f := (slide_contDiff hu hk hc).differentiable (by simp)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hp : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
    exact ((hf _).hasFDerivAt.comp_hasDerivAt t hp).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖q' t‖ ≤
      C * (1 + ∫ z, k z ^ 2 ∂complexVolume E) := by
    intro t ht
    simpa only [q', f, Real.norm_eq_abs] using
      h.slide_deriv_bound hu hk hc hs (hpath t ⟨ht.1, ht.2.le⟩)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hb
  have hh' : |f x - f y| ≤ C * (1 + ∫ z, k z ^ 2 ∂complexVolume E) := by
    simpa [q, Real.norm_eq_abs] using hh
  have hle := le_trans (le_abs_self (f x - f y)) hh'
  dsimp [f] at hle
  linarith

end KahlerExtension
