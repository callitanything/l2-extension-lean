module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Uniform bound for testing the finite mass part

For Lemma 3.3 on a plane, the constant must be independent of
the smooth test detecting capacity on a neighborhood.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]

/-- Uniform mass against bounded plurisubharmonic tests on S.
Only the compact core F of the patch and its original part in D enter. -/
def HasBoundedMixedMass (μ : Measure E) (D S F : Set E) (T : E → E →L[ℂ] E)
    (a b : E) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E → ℝ, IsUnitLeviTest S u →
    IntegrableOn (fun z => planeLevi (T z) a b u z) (F ∩ D) μ ∧
    (∫ z in F ∩ D, planeLevi (T z) a b u z ∂μ) ≤ M

end KahlerExtension
