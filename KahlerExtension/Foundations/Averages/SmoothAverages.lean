module

public import KahlerExtension.Foundations.Averages.WeakSlide
public import KahlerExtension.Foundations.Averages.KernelFamily
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# Smooth plurisubharmonic averages

Keep room for a second averaging in the weak extension argument
of Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {p : E} {R : ℝ} {K : ℕ → E → ℝ} {ρ : ℕ → ℝ}

/-- Let u be locally integrable with nonnegative Levi form in the sense of distributions on the ball
of radius 4R about `p`. Its averages with radii at most `R` are plurisubharmonic on the ball of
radius 2R. -/
theorem HasWeakLevi.smooth_averages (h : HasWeakLevi (ball p (4 * R)) u)
    (hu : LocallyIntegrable u (complexVolume E))
    (hK : ∀ n, ρ n ≤ R ∧ IsAverageKernel (complexVolume E) (ρ n) (K n)) :
    ∀ n, IsPSHOn (fun z => (slide (complexVolume E) u (K n) z : EReal))
      (ball p (2 * R)) := by
  intro n
  obtain ⟨hρR, hρ, hk, hkc, hks, hk0, hki, hkr⟩ := hK n
  apply isPSHOn_of_levi ((slide_contDiff hu hk hkc).of_le (by simp))
  intro x hx v
  apply h.slide_nonneg hu hk hkc hks hk0 _ v
  intro y hy
  have ht := dist_triangle y x p
  have hyx : dist y x ≤ ρ n := hy
  have hxp : dist x p < 2 * R := hx
  change dist y p < 4 * R
  linarith

end KahlerExtension
