module

public import KahlerExtension.Foundations.Pluripolar.CountablePolar

/-!
# Global poles from a cover by translated sets

The local sets already have poles defined on the full vector
space in the planar argument for Lemma 3.3. Countability allows
one to assemble them without an additional local-to-global theorem.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A translate of a pluripolar set is pluripolar. -/
theorem IsPluripolar.translate_preimage {K : Set E} (h : IsPluripolar K) (x : E) :
    IsPluripolar ((fun z => z - x) ⁻¹' K) := by
  obtain ⟨ψ, hψ, ⟨y, hy⟩, hp⟩ := h
  refine ⟨fun z => ψ (z - x), ?_, ⟨y + x, ?_⟩, ?_⟩
  · have hh := hψ.affine (-x) (ContinuousLinearMap.id ℂ E)
    simpa [sub_eq_add_neg, add_comm] using hh
  · simpa using hy
  · intro z hz
    exact hp (z - x) hz

/-- A set `D` is pluripolar if every point of `D` has an open neighborhood `V` such that `V` ∩ `D`
is pluripolar. -/
theorem isPluripolar_of_open_cover
    (h : ∀ z ∈ D, ∃ V : Set E, IsOpen V ∧ z ∈ V ∧ IsPluripolar (V ∩ D)) :
    IsPluripolar D := by
  by_cases hD : D.Nonempty
  · choose V hVo hzV hp using fun z : D => h z z.property
    have hcover : D ⊆ ⋃ z : D, V z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
    obtain ⟨I, hIc, hI⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover V hVo hcover
    have hIne : I.Nonempty := by
      obtain ⟨z, hz⟩ := hD
      have hh := hI hz
      simp only [mem_iUnion] at hh
      obtain ⟨i, hi, _⟩ := hh
      exact ⟨i, hi⟩
    obtain ⟨seq, hseq⟩ := hIc.exists_eq_range hIne
    apply (isPluripolar_iUnion (fun n => hp (seq n))).mono
    intro z hz
    have hh := hI hz
    simp only [mem_iUnion] at hh
    obtain ⟨i, hi, hzi⟩ := hh
    rw [hseq] at hi
    obtain ⟨n, rfl⟩ := hi
    exact mem_iUnion.mpr ⟨n, hzi, hz⟩
  · have he : D = ∅ := not_nonempty_iff_eq_empty.mp hD
    rw [he]
    exact isPluripolar_empty

end KahlerExtension
