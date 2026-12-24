module

public import Mathlib.Analysis.Complex.AbsMax

/-!
# A transverse point inside a holomorphic tube

For Lemma 5.6 apply the maximum modulus principle to the
ratio of the radius function to the scalar displacement along the disc.
-/

public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E} {x w : E} {h : ℂ → ℂ} {τ : ℂ} {p : E}

/-- Let h be entire, let the closed disc z ↦ x + z w lie in `G`, and let `p` be a point outside
`G` with |h(z)| ≤ |p - (x + z w)| for |z| = 1. If |p - (x + τ w)| < |h(τ)| at a point τ of the
open unit disc, then p - (x + τ w) is not a complex multiple of w. -/
theorem tube_transverse (hh : Differentiable ℂ h)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G) (hp : p ∉ G)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ ≤ ‖p - (x + z • w)‖)
    (hτ : ‖τ‖ < 1) (hlt : ‖p - (x + τ • w)‖ < ‖h τ‖) :
    p - (x + τ • w) ∉ Submodule.span ℂ ({w} : Set E) := by
  intro hm
  obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.mp hm
  let a : ℂ := b + τ
  have hp_eq : p = x + a • w := by
    dsimp [a]
    rw [add_smul, hb']
    abel
  have ha : 1 < ‖a‖ := by
    by_contra hn
    have hmem := hd a (le_of_not_gt hn)
    exact hp (hp_eq ▸ hmem)
  have hne (z : ℂ) (hz : ‖z‖ ≤ 1) : a - z ≠ 0 := by
    intro heq
    have : a = z := sub_eq_zero.mp heq
    rw [this] at ha
    linarith
  have hdiff : DiffContOnCl ℂ (fun z => h z / (a - z)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by
      have hz'' := closure_ball_subset_closedBall hz
      simpa [mem_closedBall, dist_zero_right] using hz''
    exact ((hh z).div ((differentiableAt_const a).sub differentiableAt_id) (hne z hz')).differentiableWithinAt
  have hnorm (z : ℂ) : ‖p - (x + z • w)‖ = ‖a - z‖ * ‖w‖ := by
    rw [hp_eq]
    have heq : (x + a • w) - (x + z • w) = (a - z) • w := by
      rw [sub_smul]
      abel
    rw [heq, norm_smul]
  have hbd : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖h z / (a - z)‖ ≤ ‖w‖ := by
    intro z hz
    have hz' : ‖z‖ = 1 := by
      have hz'' := frontier_ball_subset_sphere hz
      simpa [mem_sphere, dist_zero_right] using hz''
    have hhbound := hb z hz'
    rw [hnorm] at hhbound
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hne z (le_of_eq hz')))).2
    nlinarith
  have hmax : ‖h τ / (a - τ)‖ ≤ ‖w‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbd
      (subset_closure (by simpa [mem_ball, dist_zero_right] using hτ))
  have hτne : 0 < ‖a - τ‖ := norm_pos_iff.mpr (hne τ hτ.le)
  rw [norm_div, div_le_iff₀ hτne] at hmax
  rw [hnorm] at hlt
  nlinarith

end KahlerExtension
