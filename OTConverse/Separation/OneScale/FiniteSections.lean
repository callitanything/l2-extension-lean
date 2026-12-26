module

public import OTConverse.Separation.OneScale.LineSphere

/-! # Uniformly finite line sections -/

public section

noncomputable section

open Polynomial Set Finset
open scoped BigOperators Classical

namespace OTConverse

/-- A finite union of real-part zero sets has uniformly finite sections on the sphere,
when the functions restrict to nonconstant polynomials of uniformly bounded degree. -/
theorem polynomial_barriers_finite_sections {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Fintype ι] (q : ι → E → ℂ) (D : ℕ)
    (hp : ∀ (x v : E), v ≠ 0 → ∀ i, ∃ p : ℂ[X], 0 < p.natDegree ∧
      p.natDegree ≤ D ∧ ∀ t, q i (x + t • v) = p.eval t) :
    ∀ x v : E, v ≠ 0 → ∃ s : Finset ℂ, s.card ≤ Fintype.card ι * (2 * D) ∧
      ∀ t : ℂ, ‖x + t • v‖ = 1 → (∃ i, (q i (x + t • v)).re = 0) → t ∈ s := by
  intro x v hv
  have h (i : ι) : ∃ s : Finset ℂ, s.card ≤ 2 * D ∧
      ∀ t : ℂ, ‖x + t • v‖ = 1 → (q i (x + t • v)).re = 0 → t ∈ s := by
    obtain ⟨p, hp0, hpD, he⟩ := hp x v hv i
    obtain ⟨s, hs, hm⟩ := line_sphere_polynomial_zeros x v hv p hp0
    refine ⟨s, hs.trans (by omega), ?_⟩
    intro t ht hq
    exact hm t ht (by rwa [← he])
  let S : ι → Finset ℂ := fun i => Classical.choose (h i)
  have hS (i : ι) := Classical.choose_spec (h i)
  refine ⟨univ.biUnion S, ?_, ?_⟩
  · calc
      (univ.biUnion S).card ≤ ∑ i : ι, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, 2 * D := Finset.sum_le_sum (fun i _ => (hS i).1)
      _ = Fintype.card ι * (2 * D) := by simp
  · intro t ht ⟨i, hi⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, (hS i).2 t ht hi⟩

end OTConverse
