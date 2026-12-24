module

public import KahlerExtension.Cutoffs.DirichletIntegral.RestrictEnergy
public import KahlerExtension.Cutoffs.DirichletIntegral.AnchorMass
public import KahlerExtension.Cutoffs.DirichletIntegral.WeakCross
public import KahlerExtension.Cutoffs.DirichletIntegral.SatLimit

/-!
# Integrability and the weak Levi inequality on a common ball

The radius in Lemma 3.4(b) is fixed by the interior anchor and
the neighborhood of the energy estimate. It is independent of the weight.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {u : E → ℝ} {χ : ℕ → E → ℝ} {r : ℝ} {x y : E}

/-- Let N be open and bounded with an energy cutoff sequence for the open set D. Let the closed
r-ball about y lie in D and the closed r-balls along the segment from y to x lie in N. Then every
nonnegative measurable u that is plurisubharmonic on D and has dual bounds on N ∩ D in all
directions is integrable on the ball of radius r / 2 about x and has nonnegative distributional
Levi form there. -/
theorem weak_ball (hD : IsOpen D) (hN : IsOpen N) (hb : Bornology.IsBounded N)
    (hχ : IsEnergyCutoffSequence D N χ)
    (hr : 0 < r) (hy : closedBall y r ⊆ D) (hx : closedBall x r ⊆ N)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • (x - y)) r ⊆ N)
    (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hu : IsPSHOn (fun z => (u z : EReal)) D)
    (hd : ∀ v, HasDualBound (N ∩ D) u v) :
    IntegrableOn u (ball x (r / 2)) (complexVolume E) ∧
    HasWeakLevi (ball x (r / 2)) u := by
  have hsat := bounded_contractions hN hb hχ hum hu0 hd
  have hV : ball x (r / 2) ⊆ N :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r / 2 ≤ r))).trans hx
  have hi := integrable_at_anchor hum hu0 hsat hu hr hy hpath
  refine ⟨hi, (weak_levi_of_nonnegative hD hu (fun z _ => hu0 z)).cross
    isOpen_ball (hχ.mono hV) ?_⟩
  intro w
  obtain ⟨C, _, hC⟩ := hsat w
  exact ⟨C, DirectionalBound.of_saturation hum hu0 hi hV hC⟩

end KahlerExtension
