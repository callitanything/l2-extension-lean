module

public import KahlerExtension.Foundations.Current.Energy
public import KahlerExtension.Foundations.AffineSection.Affine

/-!
# Trace density in the directions parallel to a plane

Use the orthonormal basis of the plane in (6.8) and (6.10).
For complex dimension two, the density is four times the sum of
the two diagonal values. The formula holds in intrinsic coordinates.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- The ambient function representing the intrinsic section density. -/
def planeTrace (A : E → E →L[ℂ] E) (P : Submodule ℂ E) : E → ℝ :=
  traceDensity (fun i => ((stdOrthonormalBasis ℂ P i) : E)) (formValue ∘ A)

/-- At the point `y + x` with `x` in `P`, the trace density along `P` equals the trace density at
`x` of the restriction of `A` to the affine section `y + P`. -/
theorem planeTrace_on_section (A : E → E →L[ℂ] E) (P : Submodule ℂ E) (y : E) (x : P) :
    planeTrace A P (y + (x : E)) =
      traceDensity (stdOrthonormalBasis ℂ P)
        (formValue ∘ sectionForm y P.subtypeₗᵢ A) x := by
  simp only [planeTrace, traceDensity, Function.comp_apply, sectionForm_apply, sectionMap]
  rfl

/-- The trace density along `P` is continuous on every set on which `A` is continuous. -/
theorem planeTrace_continuousOn (hA : ContinuousOn A D) (P : Submodule ℂ E) :
    ContinuousOn (planeTrace A P) D := by
  have hq (v : E) : ContinuousOn (fun z => formValue (A z) v) D := by
    have ha : ContinuousOn (fun z => A z v) D := hA.clm_apply continuousOn_const
    have hi : ContinuousOn (fun z => inner ℂ v (A z v)) D := continuousOn_const.inner ha
    exact hi.re
  unfold planeTrace traceDensity
  exact continuousOn_const.mul (continuousOn_finsetSum _ (fun j _ => hq _))

/-- The trace density along `P` is nonnegative at every point of `D` if the form is nonnegative on
`D`. -/
theorem planeTrace_nonneg (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v) (P : Submodule ℂ E)
    {z : E} (hz : z ∈ D) : 0 ≤ planeTrace A P z := by
  unfold planeTrace traceDensity
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j hj
  exact hp z hz _

end KahlerExtension
