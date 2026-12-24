module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Uniform derivative bound for circle integrals

In the parameter argument for the variant of Lemma 5.6 with exterior division, a
one-variable Cauchy estimate on compact parameter discs is uniform on the entire contour.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {S : Set ℂ} {F : ℂ → ℂ → ℂ} {s : ℂ}

/-- Let F(w, z) be continuous for w in a neighborhood `S` of `s` and z on the unit circle, and
holomorphic in w for each fixed z. Then the derivative of F in w is bounded by one constant for
all z on the circle and all w in some neighborhood of `s` inside `S`. -/
theorem circle_parameter_bound (hs : S ∈ 𝓝 s)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ sphere (0 : ℂ) 1))
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => F w z) S) :
    ∃ U ∈ 𝓝 s, U ⊆ S ∧ ∃ B : ℝ, ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ U,
      ‖deriv (fun t => F t z) w‖ ≤ B := by
  obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp hs
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : closedBall s (2 * r) ⊆ S := by
    apply (closedBall_subset_ball ?_).trans hRS
    dsimp [r]
    linarith
  have hk : IsCompact (closedBall s (2 * r) ×ˢ sphere (0 : ℂ) 1) :=
    (isCompact_closedBall s (2 * r)).prod (isCompact_sphere (0 : ℂ) 1)
  have hcont : ContinuousOn (Function.uncurry F)
      (closedBall s (2 * r) ×ˢ sphere (0 : ℂ) 1) :=
    hc.mono (Set.prod_mono hsub Subset.rfl)
  obtain ⟨M, hM⟩ := (hk.image_of_continuousOn hcont).isBounded.exists_norm_le
  refine ⟨ball s r, ball_mem_nhds s hr, ?_, M / r, ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
  · intro z hz w hw
    have hball : closedBall w r ⊆ closedBall s (2 * r) := by
      apply closedBall_subset_closedBall'
      have : dist w s < r := mem_ball.mp hw
      linarith
    have hd' : DiffContOnCl ℂ (fun t => F t z) (ball w r) :=
      ((hd z hz).mono (closure_ball_subset_closedBall.trans (hball.trans hsub))).diffContOnCl
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd'
    intro t ht
    apply hM
    exact ⟨(t, z), ⟨hball (sphere_subset_closedBall ht), hz⟩, rfl⟩

end KahlerExtension
