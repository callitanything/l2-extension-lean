module

public import KahlerExtension.Cutoffs.CutoffLemma
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Directional energy of the smooth cutoffs

The extension argument for Lemma 3.4(b) uses only the null
complement and the directional energy decay in the ball.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {L : E → E →L[ℂ] E}

/-- Smooth cutoffs converging to one almost everywhere, with small
directional derivatives in the square integral on the testing set. -/
def IsEnergyCutoffSequence (D N : Set E) (χ : ℕ → E → ℝ) : Prop :=
  (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ D ∧
    ∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
  (∀ᵐ z ∂(complexVolume E).restrict N, Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
  (∀ v : E, Tendsto (fun n => ∫ z in N, (fderiv ℝ (χ n) z v) ^ 2
    ∂complexVolume E) atTop (𝓝 0))

/-- Let D and N be open with N \ D null, and let the form have finite trace mass on N ∩ D. Then
cutoffs as in Lemma 3.1(a) provide an energy cutoff sequence for D and N. -/
theorem HasSmoothCutoffs.energy_sequence (h : HasSmoothCutoffs D L)
    (hD : IsOpen D) (hN : IsOpen N) (hn : complexVolume E (N \ D) = 0)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E)
    (hm : (∫⁻ z in N ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ L) z)
      ∂complexVolume E) < ⊤) :
    ∃ χ : ℕ → E → ℝ, IsEnergyCutoffSequence D N χ := by
  obtain ⟨χ, hχ, hplateau⟩ := h
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hχ n).1, (hχ n).2.1, (hχ n).2.2.1, (hχ n).2.2.2.1⟩
  · have haeD : ∀ᵐ z ∂(complexVolume E).restrict N, z ∈ D := by
      apply (ae_restrict_iff' hN.measurableSet).2
      have hbad : ∀ᵐ z ∂complexVolume E, z ∉ N \ D := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn)
      filter_upwards [hbad] with z hz hzN
      by_contra hzD
      exact hz ⟨hzN, hzD⟩
    filter_upwards [haeD] with z hz
    have hh := hplateau {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have he : (fun n => χ n z) =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
      filter_upwards [hh] with n hn
      exact hn z (mem_singleton z)
    exact tendsto_const_nhds.congr' he.symm
  · intro v
    let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
    let G : ℕ → ℝ≥0∞ := fun n =>
      ∫⁻ z in N, ENNReal.ofReal (‖realGradient (χ n) z‖ ^ 2) ∂complexVolume E
    let Q : ℕ → ℝ≥0∞ := fun n =>
      ∫⁻ z in N, ENNReal.ofReal ((fderiv ℝ (χ n) z v) ^ 2) ∂complexVolume E
    have hG : Tendsto G atTop (𝓝 0) :=
      smooth_gradient_tendsto_zero (μ := complexVolume E) (B := N) hχ b hD.measurableSet hm
    have hmul : Tendsto (fun n => ENNReal.ofReal (‖v‖ ^ 2) * G n) atTop (𝓝 0) := by
      have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (‖v‖ ^ 2)))
        (Or.inr (by simp)) hG (Or.inr (by simp))
      simpa using hh
    have hpoint (n : ℕ) (z : E) :
        (fderiv ℝ (χ n) z v) ^ 2 ≤ ‖v‖ ^ 2 * ‖realGradient (χ n) z‖ ^ 2 := by
      have he : fderiv ℝ (χ n) z v = inner ℝ (realGradient (χ n) z) v := by
        change fderiv ℝ (χ n) z v = inner ℝ (gradient (χ n) z) v
        exact inner_gradient_left.symm
      rw [he]
      have hi := abs_real_inner_le_norm (realGradient (χ n) z) v
      have hi2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hi
      rw [sq_abs] at hi2
      nlinarith
    have hQ : Tendsto Q atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      · intro n
        exact bot_le
      · intro n
        dsimp [Q, G]
        calc
          _ ≤ ∫⁻ z in N, ENNReal.ofReal (‖v‖ ^ 2) *
              ENNReal.ofReal (‖realGradient (χ n) z‖ ^ 2) ∂complexVolume E := by
            apply lintegral_mono
            intro z
            change ENNReal.ofReal ((fderiv ℝ (χ n) z v) ^ 2) ≤
              ENNReal.ofReal (‖v‖ ^ 2) * ENNReal.ofReal (‖realGradient (χ n) z‖ ^ 2)
            rw [← ENNReal.ofReal_mul (sq_nonneg ‖v‖)]
            exact ENNReal.ofReal_le_ofReal (hpoint n z)
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hQreal := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hQ
    have heq (n : ℕ) : (Q n).toReal = ∫ z in N, (fderiv ℝ (χ n) z v) ^ 2 ∂complexVolume E := by
      have hd : Continuous (fun z => fderiv ℝ (χ n) z v) :=
        ((hχ n).1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hiGlobal : Integrable (fun z => (fderiv ℝ (χ n) z v) ^ 2) (complexVolume E) := by
        apply ((hd.pow 2).continuousOn.integrableOn_compact (hχ n).2.1).integrable_of_forall_notMem_eq_zero
        intro z hz
        simp [fderiv_of_notMem_tsupport ℝ hz]
      have hi : Integrable (fun z => (fderiv ℝ (χ n) z v) ^ 2) ((complexVolume E).restrict N) :=
        hiGlobal.integrableOn
      have ht := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z => sq_nonneg _)
      dsimp [Q]
      rw [← ht, ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg _)]
    simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using hQreal

end KahlerExtension
