module

public import KahlerExtension.Foundations.Current.Form
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The path distance of a continuous Hermitian form

The distance convention for Lemma 3.1 of the manuscript, in the coordinates
of an embedding e of a metric space M. The path speed is the square root
of twice the Hermitian quadratic form. In applications e identifies M with
the domain. Completeness refers to the metric on M.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace KahlerExtension

variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}

/-- The lengths of C¹ curves joining two points in the given coordinates.
The velocity is the derivative on the closed parameter interval. Allowing
any interval makes the subarc estimate a direct application of the definition. -/
def pathCosts (e : M → E) (A : E → E →L[ℂ] E) (x y : M) : Set ℝ :=
  {L | ∃ (a b : ℝ) (γ : ℝ → M) (v : ℝ → E), a ≤ b ∧ γ a = x ∧ γ b = y ∧
    ContinuousOn γ (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt (e ∘ γ) (v t) (Icc a b) t) ∧
    L = ∫ t in a..b, Real.sqrt (2 * formValue (A (e (γ t))) (v t))}

/-- The given metric is the length distance of the operator field on the
coordinate image. An infimum need not be attained. -/
def IsFormDistance (e : M → E) (A : E → E →L[ℂ] E) : Prop :=
  ∀ x y, IsGLB (pathCosts e A x y) (dist x y)

/-- The distance between the endpoints of a C¹ curve γ in M, whose image under e has velocity v,
is at most its length, the integral of √(2 `formValue (A (e (γ t))) (v t)`). -/
theorem IsFormDistance.dist_le_length (hd : IsFormDistance e A)
    {γ : ℝ → M} {v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivWithinAt (e ∘ γ) (v t) (Icc a b) t) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, Real.sqrt (2 * formValue (A (e (γ t))) (v t)) := by
  exact (hd _ _).1 ⟨a, b, γ, v, hab, rfl, rfl, hγ, hv, hder, rfl⟩

/-- For every ε > 0 two points of M are joined by a C¹ curve of length less than their distance
plus ε. -/
theorem IsFormDistance.exists_cost_lt (hd : IsFormDistance e A)
    (x y : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ∈ pathCosts e A x y, L < dist x y + ε := by
  by_contra hn
  have hbound : dist x y + ε ∈ lowerBounds (pathCosts e A x y) := by
    intro L hL
    by_contra hnot
    exact hn ⟨L, hL, lt_of_not_ge hnot⟩
  have hle := (hd x y).2 hbound
  linarith

end KahlerExtension
