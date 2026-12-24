module

public import KahlerExtension.Foundations.Averages.SlideCompare
public import KahlerExtension.Foundations.Averages.SlideLimit
public import KahlerExtension.Foundations.Plurisubharmonic.InfComparison

/-!
# The infimum of the double averages

In Lemma 3.4(b), apply the comparison at fixed second scale before
taking the infimum. This proves upper semicontinuity and the disc inequality.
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
the ball of radius 2R about `p`, with ρₙ → 0. On the ball of radius `R` the infimum of the uₙ is
plurisubharmonic, and uₙ converges to it at every point. -/
theorem slide_inf (hu : LocallyIntegrable u μ) (h0 : ∀ z, 0 ≤ u z)
    (hK : ∀ n, ρ n ≤ R ∧ IsAverageKernel μ (ρ n) (K n))
    (hf : ∀ n, IsPSHOn (fun z => (slide μ u (K n) z : EReal)) (ball p (2 * R)))
    (hr : Tendsto ρ atTop (𝓝 0)) :
    IsPSHOn (fun z => ⨅ n, (slide μ u (K n) z : EReal)) (ball p R) ∧
    ∀ z ∈ ball p R, Tendsto (fun n => (slide μ u (K n) z : EReal)) atTop
        (𝓝 (⨅ n, (slide μ u (K n) z : EReal))) := by
  let f : ℕ → E → ℝ := fun n => slide μ u (K n)
  have hR : 0 < R := ((hK 0).2.1).trans_le (hK 0).1
  have hsub : ball p R ⊆ ball p (2 * R) := ball_subset_ball (by linarith)
  have hfc (n : ℕ) : Continuous (f n) :=
    (slide_contDiff hu (hK n).2.2.1 (hK n).2.2.2.1).continuous
  have hf0 (n : ℕ) (z : E) : 0 ≤ f n z := by
    apply integral_nonneg
    intro w
    exact mul_nonneg (h0 w) ((hK n).2.2.2.2.2.1 (z - w))
  obtain ⟨M, hM⟩ := slide_compare hu h0 hK hf
  have hlim (z : E) (hz : z ∈ ball p R) :
      Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (⨅ n, (f n z : EReal))) := by
    apply tendsto_inf_of_comparison (g := fun m n => (slide μ (f m) (K n) z : EReal))
    · intro n m
      exact_mod_cast (hM n m z hz).2
    · intro m
      have hh := slide_limit_psh (μ := μ) (hfc m).locallyIntegrable (hfc m).measurable
        (hf0 m) isOpen_ball (hf m) hr (fun n => (hK n).2) (hsub hz)
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hh
  constructor
  · apply isPSHOn_of_inf_limit (fun n => (hf n).mono hsub)
    · refine ⟨M, ?_⟩
      intro n z hz
      exact_mod_cast (hM n 0 z hz).1.2
    · intro z hz n
      exact iInf_le (fun n => (f n z : EReal)) n
    · exact hlim
  · exact hlim

end KahlerExtension
