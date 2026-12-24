module

public import KahlerExtension.Cutoffs.Smooth.Plateau
public import KahlerExtension.Cutoffs.Metric.Segment

/-!
# A common difference bound before smoothing

Lemma 3.1(a). The increment in the direction v is estimated at a
translated point. All translations in the kernel support use the metric
at the original point.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : E → E →L[ℂ] E} {D : Set E} {x : E} {ρ : E → ℝ} {R r : ℝ}

/-- Let ρ have the segment bound on D, let the 2r-ball about x lie in D, and let the form at each
point of this ball be at most 4 times the form at x. Then for all small t > 0 and all y in the
r-ball about 0, the plateau function changes from x - y to x + t v - y by at most t √(8
`formValue (A x) v`) / R. -/
theorem HasSegmentBound.plateau_increment (h : HasSegmentBound D (formValue ∘ A) ρ)
    (hR : 0 < R) (hr : 0 < r) (hx : ball x (2 * r) ⊆ D)
    (hq : ∀ y ∈ ball x (2 * r), ∀ v, formValue (A y) v ≤ 4 * formValue (A x) v) (v : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ ball (0 : E) r,
      |plateau D ρ R (x + t • v - y) - plateau D ρ R (x - y)| ≤
        t * (Real.sqrt (8 * formValue (A x) v) / R) := by
  have hx0 : x ∈ ball x (2 * r) := mem_ball_self (by positivity)
  have hq0 : 0 ≤ formValue (A x) v := by have hh := hq x hx0 v; linarith
  let c : ℝ := Real.sqrt (8 * formValue (A x) v)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 8 * formValue (A x) v := Real.sq_sqrt (by positivity)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < r := by
    have hcont : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
    exact eventually_nhdsWithin_of_eventually_nhds (hcont.continuousAt.eventually_lt_const (by simpa using hr))
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht htpos
  have ht0 : 0 < t := htpos
  intro y hy
  have hy' : ‖y‖ < r := by simpa [mem_ball_zero_iff] using hy
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (x - y) + s • (t • v) ∈ D := by
    intro s hs
    apply hx
    change dist ((x - y) + s • (t • v)) x < 2 * r
    rw [dist_eq_norm]
    have he : (x - y) + s • (t • v) - x = -y + s • (t • v) := by abel
    rw [he]
    have hnorm := norm_add_le (-y) (s • (t • v))
    have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hsm : ‖s • (t • v)‖ ≤ ‖t • v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hsabs
    simp only [norm_neg] at hnorm
    linarith
  have hmetric : ∀ s ∈ Icc (0 : ℝ) 1,
      2 * (formValue ∘ A) ((x - y) + s • (t • v)) (t • v) ≤ (t * c) ^ 2 := by
    intro s hs
    have hpt : (x - y) + s • (t • v) ∈ ball x (2 * r) := by
      change dist ((x - y) + s • (t • v)) x < 2 * r
      rw [dist_eq_norm]
      have he : (x - y) + s • (t • v) - x = -y + s • (t • v) := by abel
      rw [he]
      have hnorm := norm_add_le (-y) (s • (t • v))
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hsm : ‖s • (t • v)‖ ≤ ‖t • v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hsabs
      simp only [norm_neg] at hnorm
      linarith
    have hq' := hq _ hpt v
    have htq := mul_le_mul_of_nonneg_left hq' (sq_nonneg t)
    have hform : formValue (A ((x - y) + s • (t • v))) (t • v) =
        t ^ 2 * formValue (A ((x - y) + s • (t • v))) v := by
      simpa [← RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.normSq_ofReal, pow_two] using
        formValue_smul (A ((x - y) + s • (t • v))) (t : ℂ) v
    dsimp only [Function.comp_apply]
    rw [hform, mul_pow, hc2]
    nlinarith
  have hdist := h (x - y) (t • v) (t * c) (mul_nonneg ht0.le hc) hseg hmetric
  have hdiff := plateau_diff_le (ρ := ρ) hR (hseg 1 ⟨zero_le_one, le_rfl⟩) (hseg 0 ⟨le_rfl, zero_le_one⟩)
  have he : x - y + t • v = x + t • v - y := by abel
  have hdist' : |ρ (x + t • v - y) - ρ (x - y)| ≤ t * c := by
    simpa only [he] using hdist
  have hdiff' : |plateau D ρ R (x + t • v - y) - plateau D ρ R (x - y)| ≤
      |ρ (x + t • v - y) - ρ (x - y)| / R := by
    simpa only [one_smul, zero_smul, add_zero, he] using hdiff
  calc
    _ ≤ _ := hdiff'
    _ ≤ (t * c) / R := div_le_div_of_nonneg_right hdist' hR.le
    _ = t * (Real.sqrt (8 * formValue (A x) v) / R) := by dsimp [c]; ring

end KahlerExtension
