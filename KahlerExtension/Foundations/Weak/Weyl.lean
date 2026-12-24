module

public import KahlerExtension.Foundations.Weak.Approx
public import KahlerExtension.Foundations.Weak.Glue
public import KahlerExtension.Foundations.Weak.Reproduce
public import KahlerExtension.Foundations.Weak.Truncate
public import KahlerExtension.Foundations.Weak.Removal

/-!
# A holomorphic representative for the distributional Cauchy–Riemann equation

For Lemma 3.1(b) of the manuscript we give a direct finite-dimensional proof
with two regularizations and one-variable means. The data on the whole
open set need only be locally integrable. The exceptional set in the
conclusion is measured intrinsically with the given additive Haar measure.
-/

public section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B : Set E} {u : E → ℂ} {x : E} {r : ℝ}

/-- If `u` satisfies the weak Cauchy–Riemann equation on `B` and `closedBall x (3 r) ⊆ B` with
`r > 0`, then `u` agrees almost everywhere on `ball x r` with a function holomorphic there. -/
theorem WeakCR.local_representative (hw : WeakCR μ B u) (hr : 0 < r)
    (hs : closedBall x (3 * r) ⊆ B) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f (ball x r) ∧
      u =ᵐ[μ.restrict (ball x r)] f := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let K := closedBall x (3 * r)
  have hU : ball x (3 * r) ⊆ K := ball_subset_closedBall
  obtain ⟨hu, hw'⟩ := hw.truncate (K := K) (isCompact_closedBall x (3 * r)) hs hU
  obtain ⟨k, hk, hc, hks, hrep⟩ := exists_reproducing_kernel (E := E) μ hr
  refine ⟨k ⋆[lsmul ℝ ℝ, μ] K.indicator u, ?_, ?_⟩
  · intro y hy
    have hyb : closedBall y r ⊆ ball x (3 * r) := by
      intro z hz
      have h1 : dist y x < r := hy
      have h2 : dist z y ≤ r := hz
      have h3 := dist_triangle z y x
      change dist z x < 3 * r
      linarith
    exact (hw'.differentiableAt_convolution hu hk hc hks hyb).differentiableWithinAt
  · have ha := hw'.ae_eq_convolution hr hu hk.continuous hc hrep
    filter_upwards [ha, ae_restrict_mem measurableSet_ball] with z hz hzmem
    have hzK : z ∈ K := by
      change dist z x ≤ 3 * r
      have hz' : dist z x < r := hzmem
      linarith
    simpa [hzK] using hz

/-- A function that satisfies the weak Cauchy–Riemann equation on an open set agrees almost
everywhere there with a holomorphic function on the set. -/
theorem WeakCR.holomorphic_representative (hw : WeakCR μ B u) (hB : IsOpen B) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f B ∧ u =ᵐ[μ.restrict B] f := by
  apply holomorphic_representative_of_local
  intro x hx
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.mp hB x hx
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : closedBall x (3 * r) ⊆ B := by
    apply Set.Subset.trans _ hεB
    intro y hy
    change dist y x < ε
    have hy' : dist y x ≤ 3 * r := hy
    dsimp [r] at hy'
    linarith
  obtain ⟨f, hf, ha⟩ := hw.local_representative hr hs
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_, f, hf, ha⟩
  exact (ball_subset_ball (by linarith : r ≤ 3 * r)).trans (ball_subset_closedBall.trans hs)

/-- Let the open sets `D` and `B` have cutoffs in the sense of `HasSmallCutoffs`. Every function
that is holomorphic on `B ∩ D` and square integrable on `K ∩ D` for every compact `K ⊆ B` extends
from `B ∩ D` to a holomorphic function on `B`. -/
theorem HasSmallCutoffs.extend {D : Set E} (hcut : HasSmallCutoffs μ D B)
    (hD : IsOpen D) (hB : IsOpen B) {h : E → ℂ}
    (hh : DifferentiableOn ℂ h (B ∩ D)) (h2 : SquareIntegrableUpTo μ D B h) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F B ∧ EqOn F h (B ∩ D) := by
  obtain ⟨F, hF, heq, _⟩ := hcut.extension_of_regularity hD hB
    (fun _ hw => hw.holomorphic_representative hB) hh h2
  exact ⟨F, hF, heq⟩

/-- Let the open sets `D` and `B` have cutoffs in the sense of `HasSmallCutoffs`. If `B` is
convex and meets `D`, then `B \ D` has measure zero. -/
theorem HasSmallCutoffs.null {D : Set E} (hcut : HasSmallCutoffs μ D B)
    (hD : IsOpen D) (hB : IsOpen B) (hc : Convex ℝ B) (hne : (B ∩ D).Nonempty) :
    μ (B \ D) = 0 := by
  exact hcut.null_of_regularity hD hB hc hne
    (fun _ hw => hw.holomorphic_representative hB)

end KahlerExtension
