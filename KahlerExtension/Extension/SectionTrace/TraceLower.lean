module

public import KahlerExtension.Foundations.Levi.LeviContinuous

/-!
# The negative part of the test is confined to a ball

In Lemma 7.1 estimate the weighted trace from below using only a
bound for the coefficient on the inner ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {r : ℝ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S]
  [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {m : ℕ} {θ : S → ℝ}

/-- Let θ be a C² function with compact support on the section whose Levi trace is nonnegative
outside the ball of radius r. There is a constant C ≥ 0 such that, for every continuous g ≥ 0 with
g ≤ M on this ball, the integral of g against the Levi trace of θ is at least -C M. The values of
g outside the ball do not enter the bound. -/
theorem trace_lower (ν : Measure S) [ν.IsAddHaarMeasure]
    (b : OrthonormalBasis (Fin m) ℂ S) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ)
    (hs : ∀ z : S, r ≤ ‖z‖ → 0 ≤ ∑ j, leviValue θ z (b j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : S → ℝ), Continuous g → (∀ z, 0 ≤ g z) →
      ∀ M : ℝ, 0 ≤ M → (∀ z : S, ‖z‖ < r → g z ≤ M) →
        -(C * M) ≤ ∑ j, ∫ z, g z * leviValue θ z (b j) ∂ν := by
  let t : S → ℝ := fun z => ∑ j, leviValue θ z (b j)
  have hcont (v : S) : Continuous (fun z => leviValue θ z v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : S => (x, v)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : S × S => leviValue θ q.1 q.2) ∘ (fun x : S => (x, v))) z
    exact ContinuousAt.comp (f := fun x : S => (x, v)) (x := z)
      (leviValue_continuousAt (p := z) hθ.contDiffAt v) hp
  have ht : Continuous t := continuous_finsetSum _ (fun j hj => hcont (b j))
  have hzero (z : S) (hz : z ∉ tsupport θ) (v : S) : leviValue θ z v = 0 := by
    have hd : z ∉ tsupport (fderiv ℝ θ) := fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
    have he := fderiv_of_notMem_tsupport ℝ hd
    simp [leviValue, secondReal, he]
  have htc : HasCompactSupport t := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport θ)
    intro z hz
    by_contra hn
    apply hz
    simp [t, hzero z hn]
  have hti : Integrable t ν := ht.integrable_of_hasCompactSupport htc
  refine ⟨∫ z, |t z| ∂ν, integral_nonneg (fun z => abs_nonneg _), ?_⟩
  intro g hg hg0 M hM hgb
  have hgi : Integrable (fun z => g z * t z) ν :=
    (hg.mul ht).integrable_of_hasCompactSupport htc.mul_left
  have hlow : Integrable (fun z => -(M * |t z|)) ν := (hti.abs.const_mul M).neg
  have hpoint (z : S) : -(M * |t z|) ≤ g z * t z := by
    by_cases hz : ‖z‖ < r
    · have hgt := hgb z hz
      have hleft : -(g z * |t z|) ≤ g z * t z := by
        have hh := mul_le_mul_of_nonneg_left (neg_abs_le (t z)) (hg0 z)
        nlinarith
      have hright : g z * |t z| ≤ M * |t z| :=
        mul_le_mul_of_nonneg_right hgt (abs_nonneg _)
      linarith
    · have ht0 : 0 ≤ t z := hs z (le_of_not_gt hz)
      have hp : 0 ≤ g z * t z := mul_nonneg (hg0 z) ht0
      have hm : 0 ≤ M * |t z| := mul_nonneg hM (abs_nonneg _)
      linarith
  have hb := integral_mono_ae hlow hgi (Filter.Eventually.of_forall hpoint)
  have his (j : Fin m) : Integrable (fun z => g z * leviValue θ z (b j)) ν := by
    have htcj : HasCompactSupport (fun z => leviValue θ z (b j)) := by
      apply hc.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport θ)
      intro z hz
      by_contra hn
      exact hz (hzero z hn _)
    exact (hg.mul (hcont (b j))).integrable_of_hasCompactSupport htcj.mul_left
  have heq : (∫ z, g z * t z ∂ν) = ∑ j, ∫ z, g z * leviValue θ z (b j) ∂ν := by
    simp only [t, Finset.mul_sum]
    exact integral_finsetSum _ (fun j hj => his j)
  rw [heq] at hb
  rw [integral_neg, integral_const_mul] at hb
  nlinarith

end KahlerExtension
