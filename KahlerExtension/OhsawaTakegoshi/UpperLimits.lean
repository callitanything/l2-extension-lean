module

public import KahlerExtension.OhsawaTakegoshi.RemoveTruncation

/-!
# Weights approximated from above

A uniform upper bound on the approximating weights gives normality.
The domination of the initial weight controls the right side of the
estimate in Lemma 2.3, even on a section of dimension zero.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] {μ : Measure E} [μ.IsAddHaarMeasure]
  {ν : Measure S} {D : Set E} {φ : E → EReal} {ι : S → E} {C : ℝ≥0} {M : ℝ} {w : ℕ → E → EReal}

/-- Let wₙ ≥ φ be upper semicontinuous weights on the open set D with a common real upper bound,
converging pointwise to φ on D, and let f have finite weighted integral on the section for φ. If
f has an extension to D with constant C for each wₙ that gives f finite weighted integral, then f
has an extension to D with constant C for φ. -/
theorem exists_extension_of_upper_weights (hD : IsOpen D)
    (hι : MeasurableSet (ι ⁻¹' D)) (hw : ∀ n, UpperSemicontinuousOn (w n) D)
    (hu : ∀ n, ∀ z ∈ D, w n z ≤ (M : EReal))
    (hl : ∀ n, ∀ z ∈ D, φ z ≤ w n z)
    (ht : ∀ z ∈ D, Tendsto (fun n => w n z) atTop (𝓝 (φ z)))
    {f : S → ℂ} (hfin : weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) < ⊤)
    (h : ∀ n, weightedIntegral ν (ι ⁻¹' D) f (w n ∘ ι) < ⊤ →
      ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
        weightedIntegral μ D F (w n) ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (w n ∘ ι)) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D F φ ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) := by
  let A : ℝ≥0∞ := (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι)
  have hA : A < ⊤ := ENNReal.mul_lt_top (by simp) hfin
  have hex (n : ℕ) : ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D F (w n) ≤ A := by
    have hin : weightedIntegral ν (ι ⁻¹' D) f ((w n) ∘ ι) ≤
        weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) := by
      unfold weightedIntegral
      apply setLIntegral_mono' hι
      intro z hz
      exact weightedDensity_antitone (f z) (hl n (ι z) hz)
    obtain ⟨F, hF, hEq, hBound⟩ := h n (lt_of_le_of_lt hin hfin)
    refine ⟨F, hF, hEq, hBound.trans ?_⟩
    exact mul_le_mul_right hin _
  choose F hF hEq hBound using hex
  have hlocal : LocallyBoundedFamily D F := by
    intro x hx
    obtain ⟨r, hr, hrD⟩ := isOpen_iff.mp hD x hx
    have hs : ball x (2 * (r / 2)) ⊆ D := by rwa [show 2 * (r / 2) = r by ring]
    obtain ⟨Q, hQ⟩ := norm_bound_of_weightedIntegral (by positivity) hs hF
      (fun n z hz => hu n z (hs hz)) hA hBound
    exact ⟨r / 2, by positivity, (ball_subset_ball (by linarith : r / 2 ≤ r)).trans hrD, Q, hQ⟩
  obtain ⟨σ, G, hσ, hG, hlim⟩ := hlocal.holomorphic_subseq hD hF
  refine ⟨G, hG, ?_, ?_⟩
  · intro z hz
    have ht := hlim (ι z) hz
    have he : (fun n => F (σ n) (ι z)) = fun _ => f z := by
      funext n
      exact hEq (σ n) hz
    rw [he] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · apply weightedIntegral_le_of_tendsto hD.measurableSet
    · intro n
      exact aemeasurable_weightedDensity hD (hF (σ n)).continuousOn (hw (σ n))
    · exact hlim
    · intro z hz
      exact (ht z hz).comp hσ.tendsto_atTop
    · exact Filter.Eventually.of_forall fun n => hBound (σ n)

end KahlerExtension
