module

public import KahlerExtension.Foundations.Plurisubharmonic.Comparison

/-!
# Agreement of local plurisubharmonic extensions

Lemma 5.2(c). A null complement suffices for uniqueness on every
overlap. No information on individual complex lines is assumed.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U G : Set E} [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {φ ψ : E → EReal}

/-- Two plurisubharmonic functions on an open set `U` that agree on `U ∩ D` agree on `U`, provided
that `U \ D` has measure zero. -/
theorem IsPSHOn.eqOn_of_null_complement (hφ : IsPSHOn φ U) (hψ : IsPSHOn ψ U)
    (hU : IsOpen U) (hn : μ (U \ D) = 0) (he : EqOn φ ψ (U ∩ D)) : EqOn φ ψ U := by
  apply hφ.eqOn_of_ae_eq (μ := μ) hU hψ
  apply (ae_restrict_iff' hU.measurableSet).2
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro x hx
  simp only [mem_ofPred_eq, not_imp] at hx
  have hxU : x ∈ U := hx.1
  have hneq : φ x ≠ ψ x := hx.2
  exact ⟨hxU, fun hxD => hneq (he ⟨hxU, hxD⟩)⟩

/-- Let `φ` and `ψ` be plurisubharmonic on the open sets `U` and `V`, with `U ⊆ G` and `G \ D` of
measure zero. If both agree with the same function `u` at the points of `D` in their sets, then
they agree on `U ∩ V`. -/
theorem IsPSHOn.agree_on_overlap {V : Set E} {u : E → EReal}
    (hφ : IsPSHOn φ U) (hψ : IsPSHOn ψ V) (hU : IsOpen U) (hV : IsOpen V)
    (hUG : U ⊆ G) (hn : μ (G \ D) = 0)
    (he : EqOn φ u (U ∩ D)) (he' : EqOn ψ u (V ∩ D)) : EqOn φ ψ (U ∩ V) := by
  apply (hφ.mono inter_subset_left).eqOn_of_null_complement (μ := μ) (D := D)
    (hψ.mono inter_subset_right) (hU.inter hV)
  · apply measure_mono_null _ hn
    intro x hx
    exact ⟨hUG hx.1.1, hx.2⟩
  · intro x hx
    exact (he ⟨hx.1.1, hx.2⟩).trans (he' ⟨hx.1.2, hx.2⟩).symm

end KahlerExtension
