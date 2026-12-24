module

public import KahlerExtension.Extension.SectionTrace.AnchorTrace
public import KahlerExtension.Foundations.Current.SmoothCurrent
public import KahlerExtension.Foundations.Current.Form

/-!
# Two diagonal coefficients on the smoothed slice

The uniform bound for translated masses in Lemma 7.1 also
controls two fixed unit directions in the approximating forms
on every compact subset of the inner ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

/-- Let the hypotheses of `anchor_mixed_mass` on the form and the balls hold, and let P_n be
continuous nonnegative fields whose diagonal coefficients are the averages of those of `A` on
`U ∩ D` over kernels of radius at most r. For two unit vectors v and w of a linear section through
x and a compact subset `Z` of its closed ball of radius 2 R, the integrals over `Z` of the sum of
the coefficients of P_n in the directions v and w are bounded uniformly in n. -/
theorem smoothed_slice_bound
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    {v w : S} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {Z : Set S} (hZ : IsCompact Z) (hs : Z ⊆ closedBall (0 : S) (2 * R))
    {P : ℕ → E → E →L[ℂ] E} {ρ : ℕ → ℝ} {K : ℕ → E → ℝ}
    (hP : ∀ n, Continuous (P n) ∧ (∀ z v, 0 ≤ formValue (P n z) v) ∧
      ρ n ≤ r ∧ IsAverageKernel μ (ρ n) (K n) ∧
      ∀ z v, formValue (P n z) v = slide μ (localDiagonal U D A v) (K n) z) :
    ∃ C : ℝ, ∀ n, (∫ z in Z, formValue (sectionForm x L (P n) z) v +
      formValue (sectionForm x L (P n) z) w ∂ν) ≤ C := by
  let b := stdOrthonormalBasis ℂ S
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨θ, c, hc, hθ, hθc, hθs, hθ0, hθpos, hθsign⟩ :=
    exists_trace_bump b hr (R := 4 * R) (by positivity)
  obtain ⟨M, hM⟩ := uniform_slice_mass hD hU hA hp hi h hr hrR hx hxD ν L b hθ hθc hθs hθ0 hθsign
  refine ⟨(2 / c) * M, ?_⟩
  intro n
  let Q : S → S →L[ℂ] S := sectionForm x L (P n)
  let H : S → ℝ := fun z => ∑ j, formValue (Q z) (b j)
  let G : S → ℝ := fun z => θ z * H z
  have hQ : Continuous Q := by
    have hh := sectionForm_continuousOn (D := univ) (hP n).1.continuousOn x L
    simpa only [preimage_univ, continuousOn_univ] using hh
  have hform (a : S) : Continuous (fun z => formValue (Q z) a) := by
    change Continuous (fun z => (inner ℂ a (Q z a)).re)
    exact (continuous_const.inner (𝕜 := ℂ) (hQ.clm_apply continuous_const)).re
  have hH : Continuous H := continuous_finsetSum _ (fun j _ => hform (b j))
  have hGi : Integrable G ν := (hθ.continuous.mul hH).integrable_of_hasCompactSupport hθc.mul_right
  have hterm (j : Fin (Module.finrank ℂ S)) :
      Integrable (fun z => θ z * formValue (Q z) (b j)) ν :=
    (hθ.continuous.mul (hform (b j))).integrable_of_hasCompactSupport hθc.mul_right
  have htotal : (∫ z, G z ∂ν) ≤ M := by
    have he : (∫ z, G z ∂ν) = ∑ j, translatedMass ν L θ
        (slide μ (localDiagonal U D A (L (b j))) (K n)) x := by
      simp only [G, H, Finset.mul_sum]
      rw [integral_finsetSum _ (fun j _ => hterm j)]
      apply Finset.sum_congr rfl
      intro j hj
      unfold translatedMass
      apply integral_congr_ae
      filter_upwards with z
      rw [show formValue (Q z) (b j) = formValue (P n (x + L z)) (L (b j)) by
        simpa [Q, sectionMap] using sectionForm_apply x L (P n) z (b j)]
      rw [(hP n).2.2.2.2]
    rw [he]
    exact hM (ρ n) (K n) (hP n).2.2.1 (hP n).2.2.2.1
  have hQi (z : S) (a : S) : 0 ≤ formValue (Q z) a := by
    rw [show formValue (Q z) a = formValue (P n (x + L z)) (L a) by
      simpa [Q, sectionMap] using sectionForm_apply x L (P n) z a]
    exact (hP n).2.1 _ _
  have hpoint (z : S) (hz : z ∈ Z) : formValue (Q z) v + formValue (Q z) w ≤ (2 / c) * G z := by
    have hv' := formValue_le_trace b (hQi z) v
    have hw' := formValue_le_trace b (hQi z) w
    simp only [hv, hw, one_pow, one_mul] at hv' hw'
    have hθz : c ≤ θ z := by
      apply hθpos
      have hz' := hs hz
      have hh : ‖z‖ ≤ 2 * R := by simpa [mem_closedBall, dist_zero_right] using hz'
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hH0 : 0 ≤ H z := Finset.sum_nonneg (fun j _ => hQi z (b j))
    have hdiv : 0 ≤ 2 / c := by positivity
    have hm := mul_le_mul_of_nonneg_right hθz hH0
    dsimp [G]
    have : (2 / c) * (c * H z) = 2 * H z := by field_simp
    nlinarith
  have hqi (a : S) : IntegrableOn (fun z => formValue (Q z) a) Z ν :=
    (hform a).continuousOn.integrableOn_compact hZ
  have hcomp := integral_mono_ae ((hqi v).add (hqi w)) (hGi.integrableOn.const_mul (2 / c)) (by
    filter_upwards [ae_restrict_mem hZ.measurableSet] with z hz
    exact hpoint z hz)
  rw [integral_const_mul] at hcomp
  have hG0 (z : S) : 0 ≤ G z := mul_nonneg (hθ0 z) (Finset.sum_nonneg (fun j _ => hQi z (b j)))
  have hrestrict : (∫ z in Z, G z ∂ν) ≤ ∫ z, G z ∂ν :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hG0) hGi
  have hmul := mul_le_mul_of_nonneg_left (hrestrict.trans htotal) (show 0 ≤ 2 / c by positivity)
  exact hcomp.trans hmul

end KahlerExtension
