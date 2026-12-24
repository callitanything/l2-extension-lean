module

public import KahlerExtension.Extension.SectionTrace.PotentialTrace

/-!
# Continuation on an affine section from local potentials

The printed argument for Lemma 7.1. The local mass bound is a conclusion.
The zero-dimensional case uses the same proof.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
variable {M E : Type*} [MetricSpace M] [CompleteSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}
  {G : Set E} {φ ψ : E → EReal}

/-- Lemma 7.1 from local potentials. Let `D = range e` for an open embedding e of a complete metric
space with the path distance of the continuous nonnegative form `A`. If the form has local
plurisubharmonic potentials on the open set `G ⊇ D`, and the plurisubharmonic function ψ on `G`
equals φ on `D`, then holomorphic functions with finite weighted integral continue from the section
of `D` to the section of `G` with the same weighted integral. -/
theorem IsFormDistance.continuation_of_potentials (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E)
    (hpot : HasLocalLeviPotentials (range e) G (formValue ∘ A))
    (hG : IsOpen G) (hDG : range e ⊆ G) (hψ : IsPSHOn ψ G) (hφ : EqOn ψ φ (range e)) :
    HasSectionContinuation ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      (φ ∘ sectionMap a L) (ψ ∘ sectionMap a L) := by
  let b := stdOrthonormalBasis ℂ S
  have hm := hpot.section_trace (ν := ν) he.isOpen_range hA a L b
  exact hd.continuation_of_trace he hA hp a L b hG hDG hψ.1 hψ.2.1 hφ hm

end KahlerExtension
