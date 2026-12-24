module

public import KahlerExtension.Cutoffs.Smooth.Defs
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Choosing one sequence on an open set

For Lemma 3.1(a) use a compact exhaustion inside the open set. No
component enumeration depends on the final compact set.
-/

public section

noncomputable section

open Set Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- On an open set D, smooth cutoffs with prescribed compact plateau yield one sequence of
cutoffs that eventually equals one on each compact subset of D. -/
theorem HasSmoothPlateaus.sequence (h : HasSmoothPlateaus D A) (hD : IsOpen D) :
    HasSmoothCutoffs D A := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let K := CompactExhaustion.choice D
  have hcompact (n : ℕ) : IsCompact ((Subtype.val : D → E) '' K n) :=
    (K.isCompact n).image continuous_subtypeVal
  have hsub (n : ℕ) : ((Subtype.val : D → E) '' K n) ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  choose χ hχ hplateau using fun n => h n _ (hcompact n) (hsub n)
  refine ⟨χ, hχ, ?_⟩
  intro L hL hLD
  have hpre : IsCompact ((Subtype.val : D → E) ⁻¹' L) := by
    apply (IsEmbedding.subtypeVal.isCompact_iff).2
    have heq : (Subtype.val : D → E) '' ((Subtype.val : D → E) ⁻¹' L) = L := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hLD hx⟩, hx, rfl⟩
    rw [heq]
    exact hL
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hpre
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  apply hplateau n
  exact ⟨⟨z, hLD hz⟩, K.subset hn (hN hz), rfl⟩

omit [FiniteDimensional ℂ E] in
/-- The sequence of smooth cutoffs can be chosen so that at each point of D it is eventually
equal to one. -/
theorem HasSmoothCutoffs.eventually_one (h : HasSmoothCutoffs D A) :
    ∃ χ : ℕ → E → ℝ, (∀ n, IsSmoothCutoff D A n (χ n)) ∧
      ∀ x ∈ D, ∀ᶠ n in atTop, χ n x = 1 := by
  obtain ⟨χ, hχ, hplateau⟩ := h
  refine ⟨χ, hχ, ?_⟩
  intro x hx
  have he := hplateau {x} (isCompact_singleton) (singleton_subset_iff.mpr hx)
  filter_upwards [he] with n hn
  exact hn x (mem_singleton x)

end KahlerExtension
