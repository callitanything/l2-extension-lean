module

public import KahlerExtension.OhsawaTakegoshi.InnerAverages
public import KahlerExtension.Foundations.Levi.LeviNorm

/-!
# Strictly plurisubharmonic upper approximations

A positive quadratic perturbation tends to zero on a compact subset.
Its size may depend on the weight in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D K : Set E} {φ : E → EReal} {b : ℝ}

/-- A plurisubharmonic φ on an open set D that is bounded below there is, on a compact subset K,
the pointwise limit of functions fₙ that are smooth on E. On K these functions satisfy fₙ ≥ φ
and have positive definite Levi form and a common upper bound. Nothing is claimed outside K,
where φ is unrestricted. -/
theorem IsPSHOn.strict_averages (hφ : IsPSHOn φ D) (hD : IsOpen D)
    (hb : ∀ z ∈ D, (b : EReal) ≤ φ z) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ f : ℕ → E → ℝ, ∃ B : ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧
      (∀ z ∈ K, φ z ≤ (f n z : EReal) ∧ f n z ≤ B ∧
        ∀ v : E, v ≠ 0 → 0 < leviValue (f n) z v)) ∧
      ∀ z ∈ K, Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (φ z)) := by
  obtain ⟨f, B, hf, ht⟩ := hφ.bounded_averages hD hb hK hKD
  let q := fun z : E => ‖z - 0‖ ^ 2
  have hq : ContDiff ℝ ∞ q := (contDiff_id.sub contDiff_const).norm_sq ℂ
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hq.continuous.continuousOn
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hale (n : ℕ) : a n ≤ 1 := by
    apply (div_le_self (show 0 ≤ (1 : ℝ) by simp))
    simp
  refine ⟨fun n z => f n z + a n * q z, B + A, ?_, ?_⟩
  · intro n
    refine ⟨(hf n).1.add (contDiff_const.mul hq), ?_⟩
    intro z hz
    obtain ⟨hl, hh, hpos⟩ := (hf n).2 z hz
    have hq0 : 0 ≤ q z := sq_nonneg _
    refine ⟨hl.trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
      (mul_nonneg (ha n).le hq0))), add_le_add hh ?_, ?_⟩
    · exact (mul_le_of_le_one_left hq0 (hale n)).trans ((le_abs_self _).trans (hA z hz))
    · intro w hw
      have hq2 : ContDiff ℝ 2 q := hq.of_le (by simp)
      rw [leviValue_add ((hf n).1.of_le (by simp)).contDiffAt
        (contDiff_const.mul hq2).contDiffAt, leviValue_const_mul _ hq2.contDiffAt,
        show leviValue q z w = ‖w‖ ^ 2 from leviValue_norm_sub_sq 0 z w]
      exact add_pos_of_nonneg_of_pos (hpos w) (mul_pos (ha n) (sq_pos_of_pos (norm_pos_iff.mpr hw)))
  · intro z hz
    have hzφ : φ z ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe b).trans_le (hb z (hKD hz)))
    have hc : Tendsto (fun n => a n * q z) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (q z)
    have ht' := continuous_coe_real_ereal.continuousAt.tendsto.comp hc
    have hadd := EReal.continuousAt_add (p := (φ z, ((0 : ℝ) : EReal))) (Or.inl (hφ.2.1 z (hKD hz)).ne)
      (Or.inl hzφ)
    simpa [Function.comp_def] using hadd.tendsto.comp ((ht z hz).prodMk_nhds ht')

end KahlerExtension
