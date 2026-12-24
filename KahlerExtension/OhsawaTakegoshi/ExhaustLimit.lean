module

public import KahlerExtension.OhsawaTakegoshi.GrowingNormal

/-!
# Passing prescribed data through an exhaustion

In the hyperplane reduction of Lemma 2.3 each stage may have a
different solution. The uniform estimate on the whole of each stage
controls the limit on every fixed smaller open set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E}
  {φ : E → EReal} {ι : S → E} {A : ℝ≥0∞} {Dₙ : ℕ → Set E}

/-- Let D be the increasing union of open sets Dₙ and φ plurisubharmonic on D. If the datum f has
on each Dₙ a holomorphic extension with weighted integral over Dₙ at most a fixed finite A, then
f has a holomorphic extension to D with weighted integral at most A. The extensions on different
Dₙ need not agree. -/
theorem exists_extension_of_exhaustion (ho : ∀ n, IsOpen (Dₙ n)) (hm : Monotone Dₙ)
    (hD : (⋃ n, Dₙ n) = D) (hp : IsPSHOn φ D) {f : S → ℂ} (ha : A < ⊤)
    (h : ∀ n, ∃ F : E → ℂ, DifferentiableOn ℂ F (Dₙ n) ∧
      EqOn (F ∘ ι) f (ι ⁻¹' Dₙ n) ∧ weightedIntegral μ (Dₙ n) F φ ≤ A) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D F φ ≤ A := by
  subst D
  choose g hg he hb using h
  obtain ⟨σ, G, hσ, hG, ht⟩ := holomorphic_subseq_of_exhaustion ho hm hp ha hg hb
  refine ⟨G, hG, ?_, ?_⟩
  · intro z hz
    have hh := ht (ι z) hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show ι z ∈ ⋃ n, Dₙ n from hz)
    have heq : (fun n => g (σ n) (ι z)) =ᶠ[atTop] fun _ => f z := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact he _ (hm (hn.trans (hσ.id_le n)) hk)
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' heq.symm)
  · rw [weightedIntegral, setLIntegral_iUnion_of_directed _ hm.directed_le]
    refine iSup_le fun k => ?_
    let s := fun n => σ (n + k)
    have hsub (n) : Dₙ k ⊆ Dₙ (s n) := hm ((Nat.le_add_left k n).trans (hσ.id_le _))
    have hφ := hp.mono (subset_iUnion Dₙ k)
    apply weightedIntegral_le_of_tendsto (f := fun n => g (s n)) (w := fun _ => φ)
      (μ := μ) (g := G) (u := φ) (ho k).measurableSet
    · intro n
      exact aemeasurable_weightedDensity (ho k) ((hg _).mono (hsub n)).continuousOn hφ.1
    · intro z hz
      exact (ht z (subset_iUnion Dₙ k hz)).comp (tendsto_add_atTop_nat k)
    · exact fun _ _ => tendsto_const_nhds
    · exact Eventually.of_forall fun n => (weightedIntegral_mono_set (hsub n)).trans (hb _)

end KahlerExtension
