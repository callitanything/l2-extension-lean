module

public import KahlerExtension.Foundations.Current.FiniteCoordinates
public import KahlerExtension.Foundations.Current.SlideCoordinates

/-!
# A smooth field for the local zero extension

The jointly smoothed real two-form coefficients are represented
by a single smooth operator field for the local study of the
defect in Theorem 1.2(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {D U : Set E} {A : E → E →L[ℂ] E} {k : E → ℝ}
  {r : ℝ}

/-- Let the coefficients of `A` be integrable on `U` ∩ `D`. There is one smooth operator field on
`E` whose real two-form coefficients, for all pairs of vectors, are the convolutions with the kernel
k of the coefficients of `A` extended by zero outside `U` ∩ `D`. -/
theorem exists_field_slide (hi : ∀ a b : E,
    IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (hU : IsOpen U) (hD : IsOpen D) (hk : IsAverageKernel μ r k) :
    ∃ B : E → E →L[ℂ] E, ContDiff ℝ ∞ B ∧
      ∀ x a b, realTwoForm (B x) a b =
        slide μ ((U ∩ D).indicator (fun z => realTwoForm (A z) a b)) k x := by
  let l : E × E → (E →L[ℂ] E) →L[ℝ] ℝ := fun ab =>
    (show (E →L[ℂ] E) →ₗ[ℝ] ℝ from
      { toFun := fun T => realTwoForm T ab.1 ab.2
        map_add' := by
          intro T S
          simp [realTwoForm, add_apply, inner_add_right, Complex.add_im]
          ring
        map_smul' := by
          intro c T
          simp [realTwoForm, smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.mul_im]
          ring }).toContinuousLinearMap
  obtain ⟨n, j, L, hL⟩ := exists_finite_recovery l
  let v : Fin n → E → ℝ := fun i => (U ∩ D).indicator (fun z => l (j i) (A z))
  have hv (i : Fin n) : Integrable (v i) μ := by
    exact (hi (j i).1 (j i).2).integrable_indicator (hU.inter hD).measurableSet
  let B : E → E →L[ℂ] E := fun x => L (fun i => slide μ (v i) k x)
  have hB : ContDiff ℝ ∞ B := by
    apply L.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    exact slide_contDiff (hv i).locallyIntegrable hk.2.1 hk.2.2.1
  refine ⟨B, hB, ?_⟩
  intro x a b
  have hc := slide_coordinates hv hk.2.2.1 hk.2.1.continuous ((l (a,b)).comp L) x
  change l (a,b) (L (fun i => slide μ (v i) k x)) = _
  change ((l (a,b)).comp L) (fun i => slide μ (v i) k x) = _
  rw [hc]
  congr 1
  funext z
  by_cases hz : z ∈ U ∩ D
  · simp only [v, indicator_of_mem hz]
    exact hL (A z) (a,b)
  · simp only [v, indicator_of_notMem hz]
    change (l (a,b)) (L 0) = 0
    simp


end KahlerExtension
