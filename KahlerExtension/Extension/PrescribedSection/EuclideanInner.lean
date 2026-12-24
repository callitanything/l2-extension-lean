module

public import KahlerExtension.Extension.PrescribedSection.LocalEnergyMA

/-!
# An interior estimate by Euclidean energy

For the planar case of Lemma 3.3 the larger cutoff agrees
with the plateau error on the entire support of the smaller one.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {g u χ : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {V : Set E}

/-- Let u be a smooth test with values in [0, 1] and nonnegative Levi form on `S`, and let g be C²
with compact support in `S` and equal to 1 - χ on the measurable set `V`. Then the integral over
`V` of (1 - χ)² times the Euclidean mixed density `planeLevi` of u is at most 8 times the
Euclidean energy of g. The bound does not depend on u. -/
theorem inner_bound (hV : MeasurableSet V) (hu : IsUnitLeviTest S u)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (ht : tsupport g ⊆ S)
    (he : ∀ z ∈ V, g z = 1 - χ z) (a b : E) :
    (∫ z in V, (1 - χ z) ^ 2 * planeLevi (ContinuousLinearMap.id ℂ E) a b u z ∂μ) ≤
      8 * (∫ z, planeEnergy (ContinuousLinearMap.id ℂ E) a b (fderiv ℝ g z) (fderiv ℝ g z) ∂μ) := by
  let T : E → E →L[ℂ] E := fun _ => ContinuousLinearMap.id ℂ E
  let Q : E → ℝ := fun z => g z ^ 2 * planeLevi (T z) a b u z
  have hp : ∀ z ∈ tsupport g, ∀ v : E, 0 ≤ formValue (T z) v := by
    intro z hz v
    simp [T, formValue, ← Complex.ofReal_pow]
  have hh := plane_caccioppoli (μ := μ) (T := T) contDiff_const
    (isClassicallyClosed_const univ _) hp hg hgc hu ht a b
  have hQ : Integrable Q μ := hh.1
  have hQ0 (z : E) : 0 ≤ Q z := by
    by_cases hz : z ∈ tsupport g
    · have hlev : 0 ≤ planeLevi (T z) a b u z := by
        apply planeHessian_nonneg (T z) a b _ (hp z hz)
        intro v
        have hh := (hu.2 z (ht hz)).2 v
        change 0 ≤ (secondReal u z v + secondReal u z (Complex.I • v)) / 4 at hh
        dsimp [secondReal] at hh
        linarith
      exact mul_nonneg (sq_nonneg _) hlev
    · have hg0 := image_eq_zero_of_notMem_tsupport hz
      simp [Q, hg0]
  have heq : (∫ z in V, (1 - χ z) ^ 2 * planeLevi (ContinuousLinearMap.id ℂ E) a b u z ∂μ) =
      ∫ z in V, Q z ∂μ := by
    apply setIntegral_congr_fun hV
    intro z hz
    simp [Q, T, he z hz]
  rw [heq]
  have hmono : (∫ z in V, Q z ∂μ) ≤ ∫ z, Q z ∂μ :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hQ0) hQ
  exact hmono.trans hh.2

end KahlerExtension
