module

public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.Overlap

/-!
# Gluing plurisubharmonic extensions on an open cover

Lemma 5.2(c). The null complement identifies the local
representatives on overlaps, including at their poles.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D G : Set E} [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Let `G` be open with `G \ D` of measure zero, and suppose that every point of `G` has an open
neighborhood in `G` on which some plurisubharmonic function agrees with `φ` at the points of `D`.
Then there is a plurisubharmonic function on `G` that agrees with `φ` on `G ∩ D`, and any two such
functions agree on `G`. -/
theorem exists_isPSHOn_of_local_of_null {φ : E → EReal} (hG : IsOpen G) (hn : μ (G \ D) = 0)
    (hl : ∀ x ∈ G, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧
      ∃ ψ : E → EReal, IsPSHOn ψ U ∧ EqOn ψ φ (U ∩ D)) :
    ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ (G ∩ D) ∧
      ∀ χ : E → EReal, IsPSHOn χ G → EqOn χ φ (G ∩ D) → EqOn χ ψ G := by
  classical
  choose U hU hxU hUG f hf hfe using hl
  let ψ : E → EReal := fun x => if hx : x ∈ G then f x hx x else φ x
  have hlocal (x : E) (hx : x ∈ G) : EqOn (f x hx) ψ (U x hx) := by
    intro y hy
    have hyG : y ∈ G := hUG x hx hy
    have heq := (hf x hx).agree_on_overlap (μ := μ) (hf y hyG)
      (hU x hx) (hU y hyG) (hUG x hx) hn (hfe x hx) (hfe y hyG)
    have hh := heq ⟨hy, hxU y hyG⟩
    simpa [ψ, hyG] using hh
  have hψ : IsPSHOn ψ G := by
    apply IsPSHOn.of_local hG
    intro x hx
    exact ⟨U x hx, hU x hx, hxU x hx, (hf x hx).congr (hlocal x hx)⟩
  have hψφ : EqOn ψ φ (G ∩ D) := by
    intro x hx
    have hfx := hfe x hx.1 ⟨hxU x hx.1, hx.2⟩
    simpa [ψ, hx.1] using hfx
  refine ⟨ψ, hψ, hψφ, ?_⟩
  intro χ hχ hχφ
  exact hχ.eqOn_of_null_complement hψ hG hn (hχφ.trans hψφ.symm)

end KahlerExtension
