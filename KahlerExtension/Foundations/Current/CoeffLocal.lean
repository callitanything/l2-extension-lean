module

public import KahlerExtension.Foundations.Current.Closed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuous coefficients on the original open set

For Definition 5.1(1), use one relatively compact neighborhood
to test local integrability of all coefficients simultaneously.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]
  [IsLocallyFiniteMeasure μ]

/-- The coefficients of an operator field that is continuous on the open set `D` are locally
integrable on `D`. -/
theorem localCoefficients_of_continuous (hD : IsOpen D) (hA : ContinuousOn A D) :
    HasLocalCoefficients μ D D A := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  intro x hx
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD x hx
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  intro v w
  have hsub : closedBall x (r / 2) ⊆ D :=
    (closedBall_subset_ball (by linarith)).trans hrD
  have hAv : ContinuousOn (fun z => A z v) (closedBall x (r / 2)) :=
    (hA.mono hsub).clm_apply continuousOn_const
  have hAw : ContinuousOn (fun z => A z w) (closedBall x (r / 2)) :=
    (hA.mono hsub).clm_apply continuousOn_const
  have hcoeff : ContinuousOn (fun z => realTwoForm (A z) v w) (closedBall x (r / 2)) := by
    unfold realTwoForm
    have h1 : ContinuousOn (fun z => inner ℂ v (A z w)) (closedBall x (r / 2)) :=
      continuousOn_const.inner hAw
    have h2 : ContinuousOn (fun z => inner ℂ w (A z v)) (closedBall x (r / 2)) :=
      continuousOn_const.inner hAv
    exact h1.im.sub h2.im
  apply (hcoeff.integrableOn_compact (isCompact_closedBall _ _)).mono_set
  exact inter_subset_left.trans ball_subset_closedBall

end KahlerExtension
