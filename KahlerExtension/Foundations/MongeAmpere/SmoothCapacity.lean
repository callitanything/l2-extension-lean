module

public import KahlerExtension.Foundations.MongeAmpere.SmoothMA
public import KahlerExtension.Foundations.Pluripolar.CountablePolar

/-!
# Smooth consequences of the capacity lemma

These are explicit inputs for the two-plane argument in Proposition 4.1.
Detection uses the capacity criterion and decreasing regularization in
Lemma 2.2. The second input uses the boundary behavior of the extremal
function and the vanishing of its Monge–Ampère measure off the obstacle.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] {S : Set E} {u : E → ℝ}

/-- The function `u` is smooth on `E`, and at every point of `S` its value lies in [0, 1] and its
Levi form is nonnegative. Outside `S` only smoothness is required. -/
def IsUnitLeviTest (S : Set E) (u : E → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧
    ∀ z ∈ S, u z ∈ Icc (0 : ℝ) 1 ∧ ∀ v, 0 ≤ leviValue u z v

/-- For every compact set K in the ball of radius `r` about `p` that is not pluripolar there is a
number d > 0 such that, for all 0 < s < r and every open set V with K ⊆ V ⊆ `ball p s`, some test w
in the sense of `IsUnitLeviTest (closedBall p s)` has integral of `planeMongeAmpere w a b`
over V at least d. This expresses with smooth tests that K has positive capacity. The bound d does
not depend on s or V. -/
def DetectsNonpolarCompacts (μ : Measure E) (a b p : E) (r : ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ ball p r → ¬ IsPluripolar K →
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, 0 < s → s < r →
      ∀ V : Set E, IsOpen V → K ⊆ V → V ⊆ ball p s →
        ∃ w : E → ℝ, IsUnitLeviTest (closedBall p s) w ∧
          d ≤ ∫ z in V, planeMongeAmpere w a b z ∂μ

/-- A smooth approximation to one plus the relative extremal function.
It has small mass on any prescribed compact outside the obstacle.
The inner sphere is chosen before the error tolerance. -/
def HasSmoothExtremals (μ : Measure E) (a b p : E) (r : ℝ) : Prop :=
  ∀ A : Set E, IsCompact A → A ⊆ ball p r →
    ∀ S : Set E, IsCompact S → S ⊆ ball p r →
      ∃ s : ℝ, 0 < s ∧ s < r ∧ A ⊆ ball p s ∧ S ⊆ ball p s ∧
        ∀ F L : Set E, IsCompact F → F ⊆ interior A →
          IsCompact L → L ⊆ closedBall p s \ A →
            ∀ ε : ℝ, 0 < ε → ∃ u : E → ℝ,
              IsUnitLeviTest (closedBall p s) u ∧
              (∀ z ∈ sphere p s, 1 / 2 ≤ u z) ∧
              (∀ z ∈ F, z ∉ tsupport u) ∧
              (∫ z in L, planeMongeAmpere u a b z ∂μ) ≤ ε

omit [MeasurableSpace E] in
/-- The density `planeMongeAmpere` of a test on `S` is nonnegative at every point of `S` for all
vectors `a` and `b`. -/
theorem IsUnitLeviTest.planeMongeAmpere_nonneg (hu : IsUnitLeviTest S u)
    (a b : E) {z : E} (hz : z ∈ S) : 0 ≤ planeMongeAmpere u a b z := by
  have hl := (hu.2 z hz).2
  apply planeHessian_nonneg
  · intro v
    rw [(smoothLeviField_spec hu.1).2.2.1]
    exact hl v
  · intro v
    have h := hl v
    dsimp only [leviValue, secondReal] at h
    linarith

end KahlerExtension
