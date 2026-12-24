module

public import KahlerExtension.Foundations.Averages.KernelFamily
public import KahlerExtension.Foundations.Averages.SlideSwap
public import KahlerExtension.Foundations.Averages.SlideLower
public import KahlerExtension.Foundations.Averages.SlideRange

/-!
# Commuting averages give uniform bounds

Compare each smooth average with a fixed second average on the
smaller ball in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} {p : E}
  {R : ℝ} {K : ℕ → E → ℝ} {ρ : ℕ → ℝ}

/-- Let u ≥ 0 be locally integrable, and let its averages uₙ of radius ρₙ ≤ R be plurisubharmonic on
the ball of radius 2R about `p`. On the ball of radius `R` all uₙ lie between 0 and one constant
`M`, and uₙ is at most the average of uₘ with the n-th kernel, for all n and m. -/
theorem slide_compare (hu : LocallyIntegrable u μ) (h0 : ∀ z, 0 ≤ u z)
    (hK : ∀ n, ρ n ≤ R ∧ IsAverageKernel μ (ρ n) (K n))
    (hf : ∀ n, IsPSHOn (fun z => (slide μ u (K n) z : EReal)) (ball p (2 * R))) :
    ∃ M : ℝ, ∀ n m, ∀ z ∈ ball p R,
      slide μ u (K n) z ∈ Icc 0 M ∧
      slide μ u (K n) z ≤ slide μ (slide μ u (K m)) (K n) z := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let f : ℕ → E → ℝ := fun n => slide μ u (K n)
  have hfc (n : ℕ) : Continuous (f n) :=
    (slide_contDiff hu (hK n).2.2.1 (hK n).2.2.2.1).continuous
  have hf0 (n : ℕ) (z : E) : 0 ≤ f n z := by
    apply integral_nonneg
    intro w
    exact mul_nonneg (h0 w) ((hK n).2.2.2.2.2.1 (z - w))
  have hc : IsCompact (closedBall p (2 * R)) := isCompact_closedBall p (2 * R)
  have hbound (n : ℕ) : ∃ B : ℝ, ∀ z ∈ closedBall p (2 * R), f n z ≤ B := by
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hfc n).continuousOn
    refine ⟨B, ?_⟩
    intro z hz
    exact (le_abs_self (f n z)).trans (by simpa [Real.norm_eq_abs] using hB z hz)
  choose B hB using hbound
  have hinside (n : ℕ) (z : E) (hz : z ∈ ball p R) :
      closedBall z (ρ n) ⊆ ball p (2 * R) := by
    intro w hw
    have hwz : dist w z ≤ ρ n := by simpa [mem_closedBall] using hw
    have hzp : dist z p < R := by simpa [mem_ball] using hz
    have hh := dist_triangle w z p
    change dist w p < 2 * R
    linarith [(hK n).1]
  have hcompare (n m : ℕ) (z : E) (hz : z ∈ ball p R) :
      f n z ≤ slide μ (f m) (K n) z := by
    have hkn := (hK m).2
    have hh : f n z ≤ slide μ (f n) (K m) z := by
      apply le_slide isOpen_ball (hf n) (hfc n).measurable
        (M := B n) ?_ hkn.2.1 hkn.2.2.1 hkn.2.2.2.1 hkn.2.2.2.2.1
        hkn.2.2.2.2.2.1 hkn.2.2.2.2.2.2 hkn.1 (hinside m z hz)
      intro w hw
      exact ⟨hf0 n w, hB n w (ball_subset_closedBall hw)⟩
    have hswap := slide_swap (hK n).2.2.1.continuous (hK n).2.2.2.1
      (hK m).2.2.1.continuous (hK m).2.2.2.1 hu
    change f n z ≤ slide μ (slide μ u (K n)) (K m) z at hh
    rw [hswap] at hh
    exact hh
  refine ⟨B 0, ?_⟩
  intro n m z hz
  refine ⟨⟨hf0 n z, ?_⟩, hcompare n m z hz⟩
  have hk := (hK n).2
  have hrange := slide_range (hfc 0).locallyIntegrable hk.2.1.continuous hk.2.2.1
    hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1
    (fun w hw => ⟨hf0 0 w, hB 0 w (ball_subset_closedBall (hinside n z hz hw))⟩)
  exact (hcompare n 0 z hz).trans hrange.2

end KahlerExtension
