module

public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Contact.PlaneEstimates.PolarCutoffs

/-!
# Pointwise decay of normalized poles

This is the last step of the smooth pole construction in Lemma 6.1.
Squeeze at every finite point before discarding the pole locus.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S K : Set E} {ψ : E → EReal} {M : ℝ}

/-- Let ψ be plurisubharmonic on the whole space and finite somewhere, and let `S` be compact.
Suppose that for every j there is a smooth w with w ≤ 0 and nonnegative Levi form on `S`, with w ≥
(ψ - M) / (j + 1) at the points of `S` where ψ is finite, and with w < -1 on `K \ D`. Then
`HasPlanePoles D S K` holds. -/
theorem hasPlanePoles_of_normalized {D : Set E}
    (hS : IsCompact S) (hψ : IsPSHOn ψ univ) (hf : ∃ y, ψ y ≠ ⊥)
    (h : ∀ j : ℕ, ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      (∀ z ∈ S, w z ≤ 0 ∧ (ψ z ≠ ⊥ → ((ψ z).toReal - M) / ((j : ℝ) + 1) ≤ w z) ∧
        ∀ v, 0 ≤ leviValue w z v) ∧
      (∀ z ∈ K \ D, w z < -1)) :
    HasPlanePoles D S K := by
  choose v hv using h
  refine ⟨v, ?_, ?_⟩
  · intro j
    refine ⟨(hv j).1.of_le (by norm_num), ?_, ?_⟩
    · intro z hz
      exact ⟨(hv j).2.1 z hz |>.1, (hv j).2.1 z hz |>.2.2⟩
    · intro z hz hzd
      exact (hv j).2.2 z ⟨hz, hzd⟩
  · have hmemS : ∀ᵐ z ∂(complexVolume E).restrict S, z ∈ S :=
      ae_restrict_mem hS.measurableSet
    have hfinite : ∀ᵐ z ∂(complexVolume E).restrict S, ψ z ≠ ⊥ :=
      ae_mono Measure.restrict_le_self (hψ.ae_ne_bot_univ (complexVolume E) hf)
    have hboth : ∀ᵐ z ∂(complexVolume E).restrict (S ∩ D), z ∈ S ∧ ψ z ≠ ⊥ :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hmemS.and hfinite)
    filter_upwards [hboth] with z hz
    have hden : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    have hlow : Tendsto (fun j : ℕ => ((ψ z).toReal - M) / ((j : ℝ) + 1))
        atTop (𝓝 0) := (tendsto_const_nhds.div_atTop hden)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    · intro j
      exact (hv j).2.1 z hz.1 |>.2.1 hz.2
    · intro j
      exact (hv j).2.1 z hz.1 |>.1

end KahlerExtension
