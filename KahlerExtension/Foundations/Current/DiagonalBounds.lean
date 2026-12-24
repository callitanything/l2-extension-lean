module

public import KahlerExtension.Foundations.Current.SmoothExchange

/-!
# Bounds and continuity for a local diagonal

Smoothness on the original open set supplies the bound in a
small ball at the interior anchor in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x p : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r : ℝ} [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The diagonal coefficient in the direction `v`, extended by zero outside `U` ∩ `D`, is continuous
at every point of `U` ∩ `D`, if both sets are open and `A` is continuous on `D`. -/
theorem localDiagonal_continuousAt (hU : IsOpen U) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hx : x ∈ U ∩ D) (v : E) :
    ContinuousAt (localDiagonal U D A v) x := by
  have hcont : ContinuousAt (fun z => formValue (A z) v) x := by
    have hAc := hA.continuousAt (hD.mem_nhds hx.2)
    have hv : ContinuousAt (fun z => A z v) x := hAc.clm_apply continuousAt_const
    exact (continuousAt_const.inner (𝕜 := ℂ) hv).re
  have he : localDiagonal U D A v =ᶠ[𝓝 x] (fun z => formValue (A z) v) := by
    filter_upwards [(hU.inter hD).mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  exact hcont.congr_of_eventuallyEq he

/-- On a closed ball contained in `D`, on which `A` is continuous, the diagonal coefficients are
bounded by one constant `B` times ‖v‖², uniformly in the point and the direction `v`. -/
theorem localDiagonal_bounded (hA : ContinuousOn A D) (hs : closedBall p r ⊆ D)
    (U : Set E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedBall p r, ∀ v : E,
      localDiagonal U D A v z ≤ B * ‖v‖ ^ 2 := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨C, hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn (hA.mono hs)
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro z hz v
  by_cases hzu : z ∈ U
  · have hUD : z ∈ U ∩ D := ⟨hzu, hs hz⟩
    rw [localDiagonal, indicator_of_mem hUD]
    have hAz : ‖A z‖ ≤ B := (hC z hz).trans (le_max_left _ _)
    calc
      formValue (A z) v ≤ ‖⟪v, A z v⟫_ℂ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖v‖ * ‖A z v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖A z‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A z).le_opNorm v) (norm_nonneg _)
      _ ≤ B * ‖v‖ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hAz) (sq_nonneg ‖v‖)]
  · have hUD : z ∉ U ∩ D := fun hh => hzu hh.1
    rw [localDiagonal, indicator_of_notMem hUD]
    exact mul_nonneg hB (sq_nonneg _)

omit [FiniteDimensional ℂ E] in
/-- The diagonal coefficient extended by zero is nonnegative everywhere if the form is nonnegative
on `D`. -/
theorem localDiagonal_nonneg (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (U : Set E) (v z : E) :
    0 ≤ localDiagonal U D A v z := by
  by_cases hz : z ∈ U ∩ D
  · simpa [localDiagonal, hz] using hp z hz.2 v
  · simp [localDiagonal, hz]

end KahlerExtension
