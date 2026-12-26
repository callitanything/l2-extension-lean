module

public import KahlerExtension.Foundations.Pluripolar.PoleRegular
public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.Weak.Weyl
public import OTConverse.Plane.Removal.WeakCR
public import OTConverse.Plane.Removal.Circle

/-!
# Planar removal and circles

The square-integrable and circle assertions of Lemma 2.2 of the converse theorem.
-/

public section

noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open KahlerExtension

namespace OTConverse

/-- Extension by zero across a relatively closed polar set satisfies the weak
Cauchy–Riemann equation if the original holomorphic function is locally square integrable
up to the removed set. -/
theorem weakCR_of_polar {D B : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hB : IsOpen B) (hp : IsPluripolar (B \ D))
    (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume ℂ) D B f) :
    WeakCR (complexVolume ℂ) B ((B ∩ D).indicator f) := by
  exact weakCR_polar_proof hD hB hp hf hi

/-- There are arbitrarily small circles around any point that avoid a compact polar set. -/
theorem exists_sphere_disjoint_of_polar {K : Set ℂ} (hK : IsCompact K) (hp : IsPluripolar K)
    (p : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Disjoint (sphere p r) K := by
  exact polar_avoiding_circle hK hp p hR

end OTConverse
