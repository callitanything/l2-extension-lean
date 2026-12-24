module

public import KahlerExtension.Cutoffs.Smooth.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Combining cutoffs on disjoint open sets

The union step of Lemma 3.1(a). The original cutoff functions are
already defined by zero outside their respective open sets.
-/

public section

noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D U V : Set E} {A : E → E →L[ℂ] E} {χ ψ : E → ℝ} {n : ℕ}

/-- A cutoff of index n for U is one for every larger set D on which the form is nonnegative. -/
theorem IsSmoothCutoff.mono (h : IsSmoothCutoff U A n χ) (hs : U ⊆ D)
    (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v) : IsSmoothCutoff D A n χ := by
  obtain ⟨hχ, hc, ht, hb, hq⟩ := h
  refine ⟨hχ, hc, ht.trans hs, hb, ?_⟩
  intro x hx v
  by_cases hxu : x ∈ U
  · exact hq x hxu v
  · have hnot : x ∉ tsupport χ := fun hh => hxu (ht hh)
    have he : χ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [he.fderiv_eq]
    simp [dzPart, hp x hx v]

/-- The sum of cutoffs of index n for two disjoint sets is a cutoff of index n for their union. -/
theorem IsSmoothCutoff.add_of_disjoint (h : IsSmoothCutoff U A n χ)
    (h' : IsSmoothCutoff V A n ψ) (hd : Disjoint U V) :
    IsSmoothCutoff (U ∪ V) A n (χ + ψ) := by
  obtain ⟨hχ, hc, ht, hb, hq⟩ := h
  obtain ⟨hψ, hc', ht', hb', hq'⟩ := h'
  have hzχ (x : E) (hx : x ∉ U) : χ =ᶠ[𝓝 x] 0 := by
    have hn : x ∉ tsupport χ := fun hh => hx (ht hh)
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hzψ (x : E) (hx : x ∉ V) : ψ =ᶠ[𝓝 x] 0 := by
    have hn : x ∉ tsupport ψ := fun hh => hx (ht' hh)
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  refine ⟨hχ.add hψ, hc.add hc', ?_, ?_, ?_⟩
  · exact (tsupport_add χ ψ).trans (union_subset_union ht ht')
  · intro x
    by_cases hx : x ∈ U
    · have hnv : x ∉ V := fun hv => (Set.disjoint_left.mp hd) hx hv
      have hz : ψ x = 0 := (hzψ x hnv).self_of_nhds
      simpa [hz] using hb x
    · have hz : χ x = 0 := (hzχ x hx).self_of_nhds
      simpa [hz] using hb' x
  · intro x hx v
    rcases hx with hx | hx
    · have hnv : x ∉ V := fun hv => (Set.disjoint_left.mp hd) hx hv
      have he : χ + ψ =ᶠ[𝓝 x] χ := by
        filter_upwards [hzψ x hnv] with y hy
        simp [hy]
      rw [he.fderiv_eq]
      exact hq x hx v
    · have hnu : x ∉ U := fun hu => (Set.disjoint_left.mp hd) hu hx
      have he : χ + ψ =ᶠ[𝓝 x] ψ := by
        filter_upwards [hzχ x hnu] with y hy
        simp [hy]
      rw [he.fderiv_eq]
      exact hq' x hx v

/-- The empty set has smooth cutoffs with prescribed compact plateau, for every form. -/
theorem hasSmoothPlateaus_empty (A : E → E →L[ℂ] E) :
    HasSmoothPlateaus ∅ A := by
  intro n K hK hKD
  have hK0 : K = ∅ := subset_empty_iff.mp hKD
  subst K
  refine ⟨0, ?_, by simp⟩
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
  · simp
  · intro y
    simp
  · simp

/-- If two disjoint open sets have smooth cutoffs with prescribed compact plateau, so does their
union. -/
theorem HasSmoothPlateaus.union (h : HasSmoothPlateaus U A) (h' : HasSmoothPlateaus V A)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) :
    HasSmoothPlateaus (U ∪ V) A := by
  intro n K hK hKUV
  have hKU : IsCompact (K \ V) := hK.diff hV
  have hKV : IsCompact (K \ U) := hK.diff hU
  have hsubU : K \ V ⊆ U := by
    intro x hx
    rcases hKUV hx.1 with hu | hv
    · exact hu
    · exact (hx.2 hv).elim
  have hsubV : K \ U ⊆ V := by
    intro x hx
    rcases hKUV hx.1 with hu | hv
    · exact (hx.2 hu).elim
    · exact hv
  obtain ⟨χ, hχ, hχ1⟩ := h n (K \ V) hKU hsubU
  obtain ⟨ψ, hψ, hψ1⟩ := h' n (K \ U) hKV hsubV
  refine ⟨χ + ψ, hχ.add_of_disjoint hψ hd, ?_⟩
  intro x hx
  rcases hKUV hx with hu | hv
  · have hnv : x ∉ V := fun hh => Set.disjoint_left.mp hd hu hh
    have hχx := hχ1 x ⟨hx, hnv⟩
    have hψx : ψ x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      exact hnv (hψ.2.2.1 hh)
    simp [hχx, hψx]
  · have hnu : x ∉ U := fun hh => Set.disjoint_left.mp hd hh hv
    have hψx := hψ1 x ⟨hx, hnu⟩
    have hχx : χ x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      exact hnu (hχ.2.2.1 hh)
    simp [hχx, hψx]

end KahlerExtension
