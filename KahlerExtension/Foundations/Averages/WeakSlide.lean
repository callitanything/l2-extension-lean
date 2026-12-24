module

public import KahlerExtension.Foundations.Averages.WeakOriginal
public import KahlerExtension.Foundations.Averages.SlideLevi
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# The Levi sign of a smoothed function

Evaluate the weak inequality of Lemma 3.4(b) on translated positive kernels.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {u : E → ℝ} {r : ℝ} {k : E → ℝ} {x : E}

/-- Nonnegativity of the distributional Levi form on `U` is preserved when the function is replaced
by zero outside `U`. -/
theorem HasWeakLevi.indicator (h : HasWeakLevi U u) :
    HasWeakLevi U (U.indicator u) := by
  intro g hg hgc hgs hg0 v
  have heq : (fun z => U.indicator u z * leviValue g z v) =
      fun z => u z * leviValue g z v := by
    funext z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
    · have hnot : z ∉ tsupport g := fun hh => hz (hgs hh)
      have hd : z ∉ tsupport (fderiv ℝ g) := fun hh => hnot ((tsupport_fderiv_subset ℝ) hh)
      have he := fderiv_of_notMem_tsupport ℝ hd
      simp [leviValue, secondReal, he]
  rw [heq]
  exact h g hg hgc hgs hg0 v

/-- Let u be locally integrable with nonnegative distributional Levi form on `U`, and let k be a
nonnegative smooth kernel with compact support in the closed ball of radius `r` about 0. The
convolution has nonnegative Levi form at every point `x` whose closed ball of radius `r` lies in
`U`. -/
theorem HasWeakLevi.slide_nonneg (h : HasWeakLevi U u)
    (hu : LocallyIntegrable u (complexVolume E))
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ closedBall (0 : E) r) (hp : ∀ z, 0 ≤ k z)
    (hx : closedBall x r ⊆ U) (v : E) :
    0 ≤ leviValue (slide (complexVolume E) u k) x v := by
  let g : E → ℝ := fun z => k (x - z)
  have hg : ContDiff ℝ 2 g := (hk.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hgs : tsupport g ⊆ U := by
    apply Subset.trans _ hx
    have hsub : tsupport g ⊆ (fun z : E => x - z) ⁻¹' tsupport k :=
      tsupport_comp_subset_preimage k (continuous_const.sub continuous_id)
    intro z hz
    have hz' := hs (hsub hz)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz'
  have he (z : E) : leviValue g z v = leviValue k (x - z) v := by
    have ha := leviValue_affine x (-ContinuousLinearMap.id ℂ E) z v
      (show ContDiffAt ℝ 2 k (x + (-ContinuousLinearMap.id ℂ E) z) by
        exact (hk.of_le (by simp)).contDiffAt)
    have hn : leviValue k (x - z) (-v) = leviValue k (x - z) v := by
      have hh := leviValue_smul k (x - z) v (-1 : ℂ)
      simpa using hh
    have ha' : leviValue g z v = leviValue k (x - z) (-v) := by
      simpa [g, sub_eq_add_neg] using ha
    rw [ha', hn]
  rw [slide_levi hu hk hc x v]
  change 0 ≤ ∫ z, u z * leviValue k (x - z) v ∂complexVolume E
  have hh := h g hg hgc hgs (fun z => hp (x - z)) v
  simpa only [he] using hh

end KahlerExtension
