module

public import KahlerExtension.Foundations.Current.SlideClosed
public import KahlerExtension.Foundations.Current.SlideDiagonal
public import KahlerExtension.Foundations.Current.RealIdentities
public import KahlerExtension.Foundations.Averages.KernelMass

/-!
# Smoothing a closed form with locally integrable coefficients

On a slightly smaller patch, smooth closed fields retain positivity,
converge on the original open set, and have the same smoothed
diagonals as in Lemma 7.1. The patch need not avoid the defect.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D U N : Set E}
  {A : E → E →L[ℂ] E} {r : ℝ}

/-- Let `A` be continuous and nonnegative on `D`, with coefficients integrable on `U` ∩ `D`, and let
its extension by zero satisfy all closedness tests on `U`. Let every point of `N` have its closed
ball of radius `r` > 0 in `U`. There are smooth fields Bₙ that are nonnegative on `E` and closed on
`N`. Their diagonals are the convolutions of `localDiagonal U D A v` with averaging kernels of radii
at most `r`, and their coefficients converge to those of `A` at every point of `U` ∩ `D`. -/
theorem exists_closed_approximations
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hN : ∀ x ∈ N, closedBall x r ⊆ U) :
    ∃ B : ℕ → E → E →L[ℂ] E, ∃ ρ : ℕ → ℝ, ∃ K : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (B n) ∧ IsClassicallyClosed N (B n) ∧
        (∀ z v, 0 ≤ formValue (B n z) v) ∧ ρ n ≤ r ∧ IsAverageKernel μ (ρ n) (K n) ∧
        ∀ z v, formValue (B n z) v = slide μ (localDiagonal U D A v) (K n) z) ∧
      ∀ z ∈ U ∩ D, ∀ v w, Tendsto (fun n => realTwoForm (B n z) v w)
        atTop (𝓝 (realTwoForm (A z) v w)) := by
  obtain ⟨ρ, K, hρ, hK⟩ := kernel_family μ hr
  choose B hB using fun n => exists_field_slide hi hU hD (hK n).2
  have hdiag (n : ℕ) (z v : E) :
      formValue (B n z) v = slide μ (localDiagonal U D A v) (K n) z :=
    diagonal_of_slide (hB n).2 z v
  refine ⟨B, ρ, K, ?_, ?_⟩
  · intro n
    refine ⟨(hB n).1, isClassicallyClosed_of_slide hi h hU hD (hK n).2 ?_ (hB n).2,
      ?_, (hK n).1, (hK n).2, hdiag n⟩
    · intro x hx
      exact (closedBall_subset_closedBall (hK n).1).trans (hN x hx)
    · intro z v
      rw [hdiag]
      unfold slide
      apply integral_nonneg
      intro y
      apply mul_nonneg _ ((hK n).2.2.2.2.2.1 _)
      by_cases hy : y ∈ U ∩ D
      · simp only [localDiagonal, indicator_of_mem hy]
        exact hp y hy.2 v
      · simp [localDiagonal, hy]
  · intro z hz v w
    have hd (v : E) : Tendsto (fun n => formValue (B n z) v) atTop (𝓝 (formValue (A z) v)) := by
      have hh := IsAverageKernel.tendsto_at (diagonal_integrable hi hU hD v).locallyIntegrable
        hρ (fun n => (hK n).2) (localDiagonal_continuousAt hU hD hA hz v)
      simpa only [hdiag, localDiagonal, indicator_of_mem hz] using hh
    have hh := (hd (v - Complex.I • w)).sub (hd (v + Complex.I • w))
    have hh := hh.div_const 2
    simpa only [← realTwoForm_polarization] using hh

end KahlerExtension
