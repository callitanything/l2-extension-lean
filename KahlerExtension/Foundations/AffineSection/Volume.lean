module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Euclidean section volumes

Both sides of Lemma 2.3 use the volumes of the underlying real
inner product spaces. The normalizations must agree in codimension
zero. A general additive Haar measure would introduce a scale factor.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace KahlerExtension

/-- Volume of the underlying real inner product space. -/
def complexVolume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  volume

variable {E S : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]

/-- Lebesgue measure on a finite-dimensional complex inner product space is an additive Haar
measure. -/
@[instance] theorem complexVolume_isAddHaar : (complexVolume E).IsAddHaarMeasure := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  change (volume : Measure E).IsAddHaarMeasure
  infer_instance

/-- A map `z ↦ a + L z` with a surjective complex linear isometry `L` preserves Lebesgue measure. -/
theorem complexVolume_preserving (a : E) (L : S ≃ₗᵢ[ℂ] E) :
    MeasurePreserving (fun z => a + L z) (complexVolume S) (complexVolume E) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
  let Lr : S ≃ₗᵢ[ℝ] E := ⟨L.toLinearEquiv.restrictScalars ℝ, L.norm_map⟩
  have hp : MeasurePreserving L (volume : Measure S) (volume : Measure E) :=
    Lr.measurePreserving
  have ht : MeasurePreserving (fun z : E => a + z) (volume : Measure E) (volume : Measure E) :=
    measurePreserving_add_left volume a
  exact ht.comp hp

/-- On a space of dimension zero the total mass of `complexVolume` is one. -/
theorem complexVolume_point [Subsingleton E] :
    complexVolume E univ = 1 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let b := stdOrthonormalBasis ℝ E
  have hset : parallelepiped ℝ b = (univ : Set E) := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz]
    exact zero_mem_parallelepiped b
  change (volume : Measure E) univ = 1
  rw [← hset]
  exact b.volume_parallelepiped

end KahlerExtension
