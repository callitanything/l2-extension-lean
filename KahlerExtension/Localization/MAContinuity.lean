module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity
public import KahlerExtension.Localization.MAFormula

/-!
# Integrability on bounded tests

The smooth measures used in Proposition 4.1 can be integrated on
arbitrary measurable subsets of a compact set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Monge–Ampère density of a smooth function in a frame a, b is continuous. -/
theorem continuous_planeMongeAmpere (hu : ContDiff ℝ ∞ u) (a b : E) :
    Continuous (planeMongeAmpere u a b) := by
  have hR : ContDiffOn ℝ 1 (smoothLeviField u) univ :=
    (((smoothLeviField_spec hu).1).of_le (by simp)).contDiffOn
  have hcoeff (v w : E) : Continuous (fun z => realTwoForm (smoothLeviField u z) v w) := by
    simpa only [continuousOn_univ] using (realTwoForm_contDiffOn hR v w).continuousOn
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hder : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hcyc (v w t : E) : Continuous
      (fun z => cyclicValue ((fderiv ℝ (fderiv ℝ u) z).flip t) (smoothLeviField u z) v w t) := by
    unfold cyclicValue
    simp only [ContinuousLinearMap.flip_apply]
    exact ((((hder.clm_apply continuous_const).clm_apply continuous_const).mul (hcoeff w t)).add
      (((hder.clm_apply continuous_const).clm_apply continuous_const).mul (hcoeff t v))).add
      (((hder.clm_apply continuous_const).clm_apply continuous_const).mul (hcoeff v w))
  exact ((hcyc a (Complex.I • a) b).add (hcyc a (Complex.I • a) (Complex.I • b))).add
    (hcyc b (Complex.I • b) a) |>.add (hcyc b (Complex.I • b) (Complex.I • a))

/-- The Monge–Ampère density of a bounded smooth plurisubharmonic test on a compact set S is
integrable on every subset V of S. The set V need not be measurable. -/
theorem unit_integrableOn (hu : IsUnitLeviTest S u) (hS : IsCompact S)
    (hV : V ⊆ S) (a b : E) : IntegrableOn (planeMongeAmpere u a b) V μ := by
  exact ((continuous_planeMongeAmpere hu.1 a b).continuousOn.integrableOn_compact hS).mono_set hV

end KahlerExtension
