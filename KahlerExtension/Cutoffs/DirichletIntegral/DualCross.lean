module

public import KahlerExtension.Cutoffs.DirichletIntegral.BoundedCrossing
public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalBound

/-!
# Extending a directional estimate for a bounded input

Apply the given bound before passing through the defect. The
constant in Lemma 3.4(b) is unchanged.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {u : E → ℝ} {M : ℝ} {v : E} {C : ℝ}
  {χ : ℕ → E → ℝ}

/-- Let N be open and bounded with an energy cutoff sequence for D. For a bounded measurable
function u, a directional bound on N ∩ D with constant C extends to N with the same constant. -/
theorem DirectionalBound.cross (h : DirectionalBound (N ∩ D) u v C)
    (hN : IsOpen N) (hb : Bornology.IsBounded N)
    (hχ : IsEnergyCutoffSequence D N χ)
    (hu : Measurable u) (hM : ∀ z, |u z| ≤ M) :
    DirectionalBound N u v C := by
  have hC : 0 ≤ C := by
    simpa using (h 0 contDiff_const HasCompactSupport.zero (by simp)).2
  intro g hg hgc hgs
  have hd : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdint : Integrable (fun z => fderiv ℝ g z v) (complexVolume E) :=
    hd.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)
  have hpint : Integrable (fun z => u z * fderiv ℝ g z v) (complexVolume E) := by
    apply (hdint.norm.const_mul (max M 0)).mono'
    · exact hu.aestronglyMeasurable.mul hd.aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact (hM z).trans (le_max_left _ _)
  refine ⟨hpint, ?_⟩
  have hg2 : Integrable (fun z => g z ^ 2) (complexVolume E) := by
    apply (hg.continuous.pow 2).continuousOn.integrableOn_compact hgc |>.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hbound (n : ℕ) :
      |∫ z, u z * fderiv ℝ (χ n * g) z v ∂complexVolume E| ≤
        C * (1 + ∫ z, g z ^ 2 ∂complexVolume E) := by
    have hng : ContDiff ℝ 1 (χ n * g) := ((hχ.1 n).1.of_le (by simp)).mul hg
    have hngc : HasCompactSupport (χ n * g) := hgc.mul_left
    have hngs : tsupport (χ n * g) ⊆ N ∩ D := by
      apply subset_inter
      · exact tsupport_mul_subset_right.trans hgs
      · exact tsupport_mul_subset_left.trans (hχ.1 n).2.2.1
    have hng2 : Integrable (fun z => (χ n z * g z) ^ 2) (complexVolume E) := by
      apply (hng.continuous.pow 2).continuousOn.integrableOn_compact hngc |>.integrable_of_forall_notMem_eq_zero
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    have hsq : (∫ z, (χ n z * g z) ^ 2 ∂complexVolume E) ≤
        ∫ z, g z ^ 2 ∂complexVolume E := by
      apply integral_mono hng2 hg2
      intro z
      have hz := (hχ.1 n).2.2.2 z
      have hχsq : (χ n z) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2, sq_nonneg (χ n z - 1)]
      have hh := mul_nonneg (sq_nonneg (g z)) (sub_nonneg.mpr hχsq)
      nlinarith
    have hh : 1 + (∫ z, (χ n z * g z) ^ 2 ∂complexVolume E) ≤
        1 + ∫ z, g z ^ 2 ∂complexVolume E := by linarith
    exact (h (χ n * g) hng hngc hngs).2.trans (mul_le_mul_of_nonneg_left hh hC)
  have hlim := (continuous_abs.continuousAt.tendsto.comp
    (hχ.pairing_limit hN hb hu hM hg hgc hgs v))
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)

end KahlerExtension
