module

public import KahlerExtension.Foundations.Plurisubharmonic.IntegrableDeficit

/-!
# Summable losses at a common point

In the proof of the detection criterion in Lemma 2.2 the
near-maximum point may vary with the summand. Integrate the
loss over a single inner ball before summing.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : E}

/-- Let Gₙ be finite plurisubharmonic functions on `E` that are nonpositive on the ball of radius 8
about `p`, each at least -2⁻ⁿ at some point of the closed unit ball about `p`. Then the integral of
∑ (-Gₙ) over the ball of radius 4 about `p` is finite. -/
theorem mean_loss_finite (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : ℕ → E → ℝ} (hG : ∀ n, IsPSHOn (fun z => (G n z : EReal)) univ)
    (hupper : ∀ n, ∀ z ∈ ball p 8, G n z ≤ 0)
    (hpeak : ∀ n, ∃ x ∈ closedBall p 1, -((1 / 2 : ℝ) ^ n) ≤ G n x) :
    (∫⁻ z, ∑' n : ℕ, localDeficit (ball p 4) 0 (fun y => (G n y : EReal)) z ∂μ) < ⊤ := by
  let L : ℕ → E → ℝ≥0∞ := fun n => localDeficit (ball p 4) 0 (fun y => (G n y : EReal))
  have hmeas (n : ℕ) : Measurable (L n) :=
    ((hG n).mono (subset_univ _)).measurable_localDeficit isOpen_ball 0
  have hb (n : ℕ) : (∫⁻ z, L n z ∂μ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * μ (ball (0 : E) 6) := by
    obtain ⟨x, hx, hpeakx⟩ := hpeak n
    have hx' : x ∈ ball p (2 : ℝ) := (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)) hx
    have hh := IsPSHOn.integral_deficit_bound (μ := μ) (x := p) (R := 2)
      ((hG n).mono (subset_univ _)) (by
        intro z hz
        exact_mod_cast hupper n z (by simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using hz)) hx'
    have hdx : deficit 0 (fun y => (G n y : EReal)) x ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      unfold deficit
      have he : ((0 : EReal) - (G n x : EReal)) = ((-G n x : ℝ) : EReal) := by simp
      change ((0 : EReal) - (G n x : EReal)).toENNReal ≤ _
      rw [he, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hm : deficit 0 (fun y => (G n y : EReal)) x * μ (ball (0 : E) 6) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * μ (ball (0 : E) 6) :=
      mul_le_mul_of_nonneg_right hdx zero_le
    norm_num only at hh
    exact hh.trans hm
  have hsum : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) < ⊤ := by
    apply Summable.tsum_ofReal_lt_top
    apply summable_geometric_of_norm_lt_one
    norm_num
  calc
    _ = ∑' n : ℕ, ∫⁻ z, L n z ∂μ := by
      exact lintegral_tsum (fun n => (hmeas n).aemeasurable)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * μ (ball (0 : E) 6) :=
      tsum_le_tsum hb
    _ = (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) * μ (ball (0 : E) 6) := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hsum measure_ball_lt_top


end KahlerExtension
