module

public import KahlerExtension.Foundations.AffineSection.Volume
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The volume normalization for orthogonal slicing

Formula (6.8). Use the real Euclidean volumes of both complex
subspaces, including the unit point mass on a zero-dimensional factor.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- The sum map from the product of the orthogonal complement of `P` and `P` to `E` carries the
product of the two Lebesgue measures to Lebesgue measure on `E`. A subspace of dimension zero has
the unit point mass. -/
theorem orthogonal_sum_preserving (P : Submodule ℂ E) :
    MeasurePreserving (fun z : (Pᗮ : Submodule ℂ E) × P => (z.1 : E) + (z.2 : E))
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) (complexVolume E) := by
  let : InnerProductSpace ℝ P := InnerProductSpace.rclikeToReal ℂ P
  let : InnerProductSpace ℝ (Pᗮ : Submodule ℂ E) :=
    InnerProductSpace.rclikeToReal ℂ (Pᗮ : Submodule ℂ E)
  have hswap : MeasurePreserving Prod.swap
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P))
      ((complexVolume ↥P).prod (complexVolume ↥(Pᗮ))) := Measure.measurePreserving_swap
  have hlp : MeasurePreserving (WithLp.toLp 2 : P × (Pᗮ : Submodule ℂ E) → WithLp 2 (P × (Pᗮ : Submodule ℂ E)))
      ((complexVolume ↥P).prod (complexVolume ↥(Pᗮ))) (complexVolume (WithLp 2 (P × (Pᗮ : Submodule ℂ E)))) := by
    exact WithLp.volume_preserving_toLp P (Pᗮ : Submodule ℂ E)
  have horth := complexVolume_preserving (0 : E) P.orthogonalDecomposition.symm
  have hall := horth.comp (hlp.comp hswap)
  convert hall using 1
  funext z
  simp [Function.comp_def, add_comm]

end KahlerExtension
