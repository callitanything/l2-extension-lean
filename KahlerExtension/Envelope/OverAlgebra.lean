module

public import KahlerExtension.Envelope.Over

/-!
# Algebra of holomorphic functions on a Riemann domain

For Lemma 6.4, prove holomorphicity of the lifted division identity
directly in the projection coordinates.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace KahlerExtension

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {π : X → E} {F H : X → ℂ}

/-- Constant functions are holomorphic in the coordinates given by π, for every map π. -/
theorem holomorphicOver_const (π : X → E) (c : ℂ) :
    HolomorphicOver π (fun _ => c) := by
  intro x
  exact ⟨univ, fun _ => c, isOpen_univ, mem_univ _, differentiableOn_const _, Filter.Eventually.of_forall fun _ => rfl⟩

/-- The sum of two functions that are holomorphic in the coordinates given by π is holomorphic in
these coordinates. -/
theorem HolomorphicOver.add (hF : HolomorphicOver π F) (hH : HolomorphicOver π H) :
    HolomorphicOver π (fun x => F x + H x) := by
  intro x
  obtain ⟨U, f, hU, hxU, hf, hFe⟩ := hF x
  obtain ⟨V, g, hV, hxV, hg, hHe⟩ := hH x
  refine ⟨U ∩ V, fun z => f z + g z, hU.inter hV, ⟨hxU, hxV⟩,
    (hf.mono inter_subset_left).add (hg.mono inter_subset_right), ?_⟩
  filter_upwards [hFe, hHe] with z hz hz'
  simp [hz, hz']

/-- The product of two functions that are holomorphic in the coordinates given by π is holomorphic
in these coordinates. -/
theorem HolomorphicOver.mul (hF : HolomorphicOver π F) (hH : HolomorphicOver π H) :
    HolomorphicOver π (fun x => F x * H x) := by
  intro x
  obtain ⟨U, f, hU, hxU, hf, hFe⟩ := hF x
  obtain ⟨V, g, hV, hxV, hg, hHe⟩ := hH x
  refine ⟨U ∩ V, fun z => f z * g z, hU.inter hV, ⟨hxU, hxV⟩,
    (hf.mono inter_subset_left).mul (hg.mono inter_subset_right), ?_⟩
  filter_upwards [hFe, hHe] with z hz hz'
  simp [hz, hz']

/-- A finite sum of functions that are holomorphic in the coordinates given by π is holomorphic in
these coordinates. -/
theorem holomorphicOver_sum {ι : Type*} {f : ι → X → ℂ} (s : Finset ι)
    (h : ∀ j ∈ s, HolomorphicOver π (f j)) : HolomorphicOver π (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphicOver_const π 0
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hi'.add hs

/-- For a continuous complex linear form L and a point y, the function x ↦ L(π(x) - y) is
holomorphic in the coordinates given by π. -/
theorem holomorphicOver_linear (π : X → E) (L : E →L[ℂ] ℂ) (y : E) :
    HolomorphicOver π (fun x => L (π x - y)) := by
  intro x
  refine ⟨univ, (fun z => L (z - y)), isOpen_univ, mem_univ _, ?_, Filter.Eventually.of_forall (fun _ => rfl)⟩
  exact L.differentiable.differentiableOn.comp (differentiableOn_id.sub (differentiableOn_const y)) (mapsTo_univ _ _)

end KahlerExtension
