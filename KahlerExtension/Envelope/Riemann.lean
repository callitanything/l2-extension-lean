module

public import KahlerExtension.Envelope.OverAlgebra
public import KahlerExtension.Ambient.Division

/-!
# The Riemann domain inclusion by division

Lemma 6.4, conditional on the division conclusion at exterior
points. Only continuity of the section of the projection is required.
No density or injectivity of the projection is assumed.
-/

public section

noncomputable section

open Set Topology

namespace KahlerExtension

variable {X E : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D Ω : Set E}
  {π : X → E} {ι : D → X}

/-- Let π : X → E be a local homeomorphism from a connected space, with a continuous section ι
over a nonempty open set `D ⊆ Ω`. Suppose that every holomorphic f on `Ω` has a function on X,
holomorphic in the coordinates given by π, that agrees with f on the section over `D`. If `Ω` has
a division identity at every point outside `Ω`, then the image of π lies in `Ω`. -/
theorem range_subset_of_hasDivisionAt (hπ : IsLocalHomeomorph π) (hi : Continuous ι)
    (hsec : ∀ z : D, π (ι z) = (z : E)) (hD : IsOpen D) (hne : D.Nonempty) (hs : D ⊆ Ω)
    (hext : ∀ f : E → ℂ, DifferentiableOn ℂ f Ω →
      ∃ F : X → ℂ, HolomorphicOver π F ∧ ∀ z : D, F (ι z) = f z)
    (hdiv : ∀ y ∉ Ω, HasDivisionAt Ω y) : range π ⊆ Ω := by
  classical
  have hcomp : π ∘ ι = (Subtype.val : D → E) := funext hsec
  have hiOpen : IsOpenEmbedding ι := hπ.isOpenEmbedding_of_comp (hcomp ▸ hD.isOpenEmbedding_subtypeVal) hi
  have hOpen : IsOpen (range ι) := hiOpen.isOpen_range
  have hnon : (range ι).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨ι ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩⟩
  intro y hy
  by_contra hyΩ
  obtain ⟨m, L, a, ha, hid⟩ := hdiv y hyΩ
  choose b hb hba using fun j => hext (a j) (ha j)
  let H : X → ℂ := fun x => ∑ j, L j (π x - y) * b j x
  have hH : HolomorphicOver π H := by
    apply holomorphicOver_sum
    intro j hj
    exact (holomorphicOver_linear π (L j) y).mul (hb j)
  have hEq : EqOn H (fun _ => (1 : ℂ)) (range ι) := by
    rintro z ⟨w, rfl⟩
    change (∑ j, L j (π (ι w) - y) * b j (ι w)) = 1
    simp only [hsec, hba]
    exact hid w (hs w.property)
  have hall : H = fun _ => (1 : ℂ) :=
    hH.eq_of_open hπ (holomorphicOver_const π 1) hOpen hnon hEq
  obtain ⟨z, rfl⟩ := hy
  have hh := congrFun hall z
  simp [H] at hh

end KahlerExtension
