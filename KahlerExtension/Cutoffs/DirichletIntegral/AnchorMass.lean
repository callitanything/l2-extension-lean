module

public import KahlerExtension.Cutoffs.DirichletIntegral.FatouSat
public import KahlerExtension.Cutoffs.DirichletIntegral.SlidePlateau
public import KahlerExtension.Cutoffs.DirichletIntegral.SlideBound
public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact

/-!
# Local integrability at the end of a segment

A step of Lemma 3.4(b). A nonnegative function that is bounded near one end of a segment, and whose
saturations satisfy uniform directional bounds along the segment, is integrable near the other end.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {u : E → ℝ} {r : ℝ} {x y : E}

/-- Let u ≥ 0 be measurable, real plurisubharmonic on D, and suppose that for each direction all
saturations of u satisfy one directional bound on N. If the closed r-ball about y lies in D and
the closed r-balls along the segment from y to x lie in N, then u is integrable on the ball of
radius r / 2 about x. -/
theorem integrable_at_anchor (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hsat : ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, DirectionalBound N (saturation n ∘ u) v C)
    (hpsh : IsPSHOn (fun z => (u z : EReal)) D)
    (hr : 0 < r) (hy : closedBall y r ⊆ D)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • (x - y)) r ⊆ N) :
    IntegrableOn u (ball x (r / 2)) (complexVolume E) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨M, hM, hMb⟩ := hpsh.compact_bound (isCompact_closedBall y r) hy
  have hy' : ∀ z ∈ closedBall y r, u z ≤ M := by
    intro z hz
    exact_mod_cast hMb z hz
  obtain ⟨k, hk, hkc, hks, hkb, hk1, hkderiv⟩ :=
    radial_cutoff (0 : E) (a := r / 2) (r := r) (by linarith) (by linarith)
  obtain ⟨C, hC, hCbound⟩ := hsat (x - y)
  let B : ℝ := M * (complexVolume E).real (closedBall y r) +
    C * (1 + ∫ z, k z ^ 2 ∂complexVolume E)
  apply integrable_of_sat_bound (μ := (complexVolume E).restrict (ball x (r / 2))) hum hu0
  · intro n
    exact ((sat_locallyIntegrable hum hu0 n).integrableOn_isCompact
      (isCompact_closedBall x (r / 2))).mono_set ball_subset_closedBall
  · intro n
    have hp := slide_plateau hum hu0 hk.continuous hkc hks hkb hk1 hM.le hy' x n
    have hb := (hCbound n).slide_bound (sat_locallyIntegrable hum hu0 n) hk hkc
      (hks.trans ball_subset_closedBall) hpath
    change (∫ z in ball x (r / 2), saturation n (u z) ∂complexVolume E) ≤ B
    dsimp [B]
    linarith [hp.1, hp.2]

end KahlerExtension
