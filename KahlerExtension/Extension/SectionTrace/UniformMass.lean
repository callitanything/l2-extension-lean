module

public import KahlerExtension.Extension.SectionTrace.MassEstimate
public import KahlerExtension.Foundations.Current.SmoothedAnchor

/-!
# Uniform interior control of all smoothed section masses

Use the fixed interior ball for the negative part of the trace
and the common exchange identity on the larger patch for Lemma 7.1.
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
  {m : ℕ} {θ : S → ℝ}

/-- Let the hypotheses of `anchor_trace` on the form and the balls hold. Let θ ≥ 0 be a C² test on
the section, supported in the closed ball of radius 4 R, whose Levi trace is nonnegative outside
the ball of radius r. Average the diagonal coefficients of the form on `U ∩ D` over a kernel of
radius at most r. The sum over an orthonormal basis of the translated masses at x of these
averages is bounded by one constant for all such kernels. -/
theorem uniform_slice_mass (hD : IsOpen D) (hU : IsOpen U) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
       ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (b : OrthonormalBasis (Fin m) ℂ S) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (ht : tsupport θ ⊆ closedBall (0 : S) (4 * R))
    (hθ0 : ∀ z, 0 ≤ θ z)
    (hs : ∀ z : S, r ≤ ‖z‖ → 0 ≤ ∑ j, leviValue θ z (b j)) :
    ∃ C : ℝ, ∀ (d : ℝ) (k : E → ℝ), d ≤ r → IsAverageKernel μ d k →
      (∑ j, translatedMass ν L θ
        (slide μ (localDiagonal U D A (L (b j))) k) x) ≤ C := by
  obtain ⟨B, hB, hbd⟩ := localDiagonal_bounded hA hxD U
  let M : Fin m → ℝ := fun j => ∫ y, localDiagonal U D A (L (b j)) y ∂μ
  obtain ⟨C, hC⟩ := exists_mass_estimate μ ν L b hθ hc hθ0 hs x hr hB M
  refine ⟨C, ?_⟩
  intro d k hd hk
  let q : E → E → ℝ := fun v => slide μ (localDiagonal U D A v) k
  have hqi (v : E) : Integrable (localDiagonal U D A v) μ := diagonal_integrable hi hU hD v
  have hq (v : E) : ContDiff ℝ 2 (q v) :=
    (slide_contDiff (hqi v).locallyIntegrable hk.2.1 hk.2.2.1).of_le (by simp)
  have hq0 (v z : E) : 0 ≤ q v z := by
    apply integral_nonneg
    intro w
    exact mul_nonneg (localDiagonal_nonneg hp U v w) (hk.2.2.2.2.1 (z - w))
  have hmass (j : Fin m) : Integrable (q (L (b j))) μ ∧
      (∫ y, q (L (b j)) y ∂μ) = M j := hk.mass (hqi _)
  have hgeom (y : E) (z : S) (w : E) :
      dist w x ≤ dist w (y + L z) + ‖z‖ + dist y x := by
    have h1 := dist_triangle w (y + L z) x
    have h2 := dist_triangle (y + L z) y x
    have he : dist (y + L z) y = ‖z‖ := by
      simp [dist_eq_norm]
    linarith
  have hinner (y : E) (hy : y ∈ ball x r) (z : S) (hz : ‖z‖ < r) :
      closedBall (y + L z) d ⊆ closedBall x (3 * r) := by
    intro w hw
    have hwy : dist w (y + L z) ≤ d := hw
    have hyx : dist y x < r := hy
    have hh := hgeom y z w
    change dist w x ≤ 3 * r
    linarith
  have houter (y : E) (hy : y ∈ ball x r) (z : S) (hz : z ∈ tsupport θ) :
      closedBall (y + L z) d ⊆ U := by
    intro w hw
    apply hx
    have hwy : dist w (y + L z) ≤ d := hw
    have hyx : dist y x < r := hy
    have hzn : ‖z‖ ≤ 4 * R := by simpa [mem_closedBall, dist_zero_right] using ht hz
    have hh := hgeom y z w
    change dist w x ≤ 6 * R
    linarith
  apply hC q hq hq0 hmass
  · intro y hy v z hz
    exact smooth_diagonal_ball hi hD hU hp hbd hk (hinner y hy z hz) v
  · intro y hy v j z hz
    exact smooth_exchange hi h hU hD hk (houter y hy z hz) (L (b j)) v

end KahlerExtension
