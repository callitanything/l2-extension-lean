module

public import KahlerExtension.Foundations.Pluripolar.PeakSeries
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# A common lower bound for partial sums

For Lemma 2.2 use the finite sum of losses on a fixed inner
ball to choose one point where the limiting pole is finite.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {p : E}

/-- Let Gₙ be finite plurisubharmonic functions on `E` that are nonpositive on the ball of radius 8
about `p`, each at least -2⁻ⁿ at some point of the closed unit ball about `p`. Then there is one
point at which all partial sums of the series ∑ Gₙ are bounded below by a common real number. -/
theorem partial_sum_lower
    {G : ℕ → E → ℝ} (hG : ∀ n, IsPSHOn (fun z => (G n z : EReal)) univ)
    (hupper : ∀ n, ∀ z ∈ ball p 8, G n z ≤ 0)
    (hpeak : ∀ n, ∃ x ∈ closedBall p 1, -((1 / 2 : ℝ) ^ n) ≤ G n x) :
    ∃ y : E, ∃ L : ℝ, ∀ n : ℕ,
      (L : EReal) ≤ ∑ i ∈ Finset.range n, (G i y : EReal) := by
  let μ := complexVolume E
  let l : ℕ → E → ℝ≥0∞ := fun n => localDeficit (ball p 4) 0 (fun z => (G n z : EReal))
  have hl (n : ℕ) : Measurable (l n) :=
    ((hG n).mono (subset_univ _)).measurable_localDeficit isOpen_ball 0
  have hm : Measurable (fun z => ∑' n, l n z) := Measurable.tsum (fun n => hl n)
  have hfin : (∫⁻ z, ∑' n, l n z ∂μ) < ⊤ := mean_loss_finite μ hG hupper hpeak
  have hae : ∀ᵐ z ∂μ.restrict (ball p 4), (∑' n, l n z) < ⊤ :=
    ae_restrict_of_ae (ae_lt_top hm hfin.ne)
  have : (ae (μ.restrict (ball p 4))).NeBot := ae_restrict_neBot.mpr
    (measure_ball_pos μ p (by norm_num)).ne'
  obtain ⟨y, hy, hyfin⟩ := (show ∀ᵐ z ∂μ.restrict (ball p 4),
    z ∈ ball p 4 ∧ (∑' n, l n z) < ⊤ from (ae_restrict_mem isOpen_ball.measurableSet).and hae).exists
  refine ⟨y, - (∑' n, l n y).toReal, ?_⟩
  intro n
  have hsum : (∑ i ∈ Finset.range n, l i y) ≤ ∑' i, l i y := sum_le_tsum _
  have hfinite (i : ℕ) : l i y ≠ ⊤ :=
    ne_top_of_le_ne_top hyfin.ne (le_tsum (fun n => l n y) i)
  have hreal := ENNReal.toReal_mono hyfin.ne hsum
  rw [ENNReal.toReal_sum (fun i _ => hfinite i)] at hreal
  have he (i : ℕ) : (l i y).toReal = - G i y := by
    have hy8 : y ∈ ball p 8 := ball_subset_ball (by norm_num : (4 : ℝ) ≤ 8) hy
    simpa [l] using localDeficit_real hy (rfl : (G i y : EReal) = (G i y : EReal)) (hupper i y hy8)
  simp_rw [he] at hreal
  have hh : -(∑' i, l i y).toReal ≤ ∑ i ∈ Finset.range n, G i y := by
    rw [Finset.sum_neg_distrib] at hreal
    linarith
  have heq (m : ℕ) : ((∑ i ∈ Finset.range m, G i y : ℝ) : EReal) =
      ∑ i ∈ Finset.range m, (G i y : EReal) := by
    induction m with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ, ← ih, EReal.coe_add]
  rw [← heq n]
  exact EReal.coe_le_coe_iff.mpr hh

end KahlerExtension
