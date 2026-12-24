module

public import KahlerExtension.Foundations.Averages.Slide
public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalBound

/-!
# Uniform derivative bound for a translated test

The derivative in the center has the opposite sign from the
derivative in the test variable. The cost is unchanged by
translation or reflection.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N : Set E} {u : E → ℝ} {v : E} {C r : ℝ} {k : E → ℝ} {x : E}

/-- Let u be locally integrable with a directional bound on N in the direction v, and let k be
smooth with support in the closed r-ball about 0. If the closed r-ball about x lies in N, the
derivative at x in the direction v of the convolution of u with k is at most C (1 + ∫ k²) in
absolute value. -/
theorem DirectionalBound.slide_deriv_bound (h : DirectionalBound N u v C)
    (hu : LocallyIntegrable u (complexVolume E)) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ closedBall (0 : E) r) (hx : closedBall x r ⊆ N) :
    |fderiv ℝ (slide (complexVolume E) u k) x v| ≤
      C * (1 + ∫ z, k z ^ 2 ∂complexVolume E) := by
  let g : E → ℝ := fun z => k (x - z)
  have hg : ContDiff ℝ 1 g := (hk.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hgs : tsupport g ⊆ N := by
    apply Subset.trans _ hx
    have hsub : tsupport g ⊆ (fun z : E => x - z) ⁻¹' tsupport k :=
      tsupport_comp_subset_preimage k (continuous_const.sub continuous_id)
    intro z hz
    have hz' := hs (hsub hz)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz'
  have hd (z : E) : fderiv ℝ g z v = -fderiv ℝ k (x - z) v := by
    have hmap : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) z := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using
        (hasFDerivAt_const x z).sub (hasFDerivAt_id z)
    have he := ((hk.differentiable (by simp) (x - z)).hasFDerivAt.comp z hmap).fderiv
    change fderiv ℝ (k ∘ fun z : E => x - z) z v = _
    rw [he]
    simp
  have hsq : (∫ z, g z ^ 2 ∂complexVolume E) = ∫ z, k z ^ 2 ∂complexVolume E := by
    change (∫ z, k (x - z) ^ 2 ∂complexVolume E) = _
    exact integral_sub_left_eq_self (fun z : E => k z ^ 2) (complexVolume E) x
  have hh := (h g hg hgc hgs).2
  rw [hsq] at hh
  have hpair : (fun z => u z * fderiv ℝ g z v) =
      fun z => -(u z * fderiv ℝ k (x - z) v) := by
    funext z
    rw [hd]
    ring
  rw [hpair, integral_neg, abs_neg] at hh
  rw [slide_deriv hu hk hc x v]
  exact hh

end KahlerExtension
