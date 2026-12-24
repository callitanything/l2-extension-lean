module

public import KahlerExtension.Contact.Configuration.LogDistance

/-!
# Maximizing the perturbed logarithmic distance

The positive quadratic perturbation in Lemma 5.6 still allows
a strict gap between the boundary and an interior maximum.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E} {x w : E} {g : ℂ → ℂ}

/-- Logarithmic discrepancy on the affine disc with a strict quadratic term. -/
def contactDefect (G : Set E) (x w : E) (g : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℝ :=
  logBarrier G (x + z • w) - (g z).re + ε * ‖z‖ ^ 2

/-- Let the closed affine disc z ↦ x + z w lie in the open set `G`, and let g be continuous with
-log dist(·, Gᶜ) < Re g on the boundary of the disc and Re g(0) < -log dist(x, Gᶜ). Then for some
ε > 0 the function `contactDefect G x w g ε` attains its maximum over the closed unit disc at a
point τ with |τ| < 1, and the maximum is greater than ε. -/
theorem contact_maximum (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hg : Continuous g) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → logBarrier G (x + z • w) < (g z).re)
    (h0 : (g 0).re < logBarrier G x) :
    ∃ (ε : ℝ) (τ : ℂ), 0 < ε ∧ ‖τ‖ < 1 ∧ ε < contactDefect G x w g ε τ ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → contactDefect G x w g ε z ≤ contactDefect G x w g ε τ := by
  let ε : ℝ := (logBarrier G x - (g 0).re) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmap : Continuous (fun z : ℂ => x + z • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (contactDefect G x w g ε) (closedBall 0 1) := by
    have hm : MapsTo (fun z : ℂ => x + z • w) (closedBall 0 1) G := by
      intro z hz
      apply hd
      simpa [mem_closedBall, dist_zero_right] using hz
    unfold contactDefect
    exact (((continuousOn_logBarrier hG hne).comp hmap.continuousOn hm).sub
      (Complex.continuous_re.comp hg).continuousOn).add
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨τ, hτ, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, by simp⟩ hcont
  have hτle : ‖τ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hτ
  have h0max : contactDefect G x w g ε 0 ≤ contactDefect G x w g ε τ :=
    hmax (by simp)
  have hlarge : ε < contactDefect G x w g ε τ := by
    have hval : contactDefect G x w g ε 0 = logBarrier G x - (g 0).re := by
      simp [contactDefect]
    rw [hval] at h0max
    dsimp [ε] at *
    linarith
  have hτlt : ‖τ‖ < 1 := by
    by_contra hn
    have heq : ‖τ‖ = 1 := le_antisymm hτle (le_of_not_gt hn)
    have hh := hb τ heq
    unfold contactDefect at hlarge
    rw [heq] at hlarge
    norm_num at hlarge
    linarith
  refine ⟨ε, τ, hε, hτlt, hlarge, ?_⟩
  intro z hz
  apply hmax
  simpa [mem_closedBall, dist_zero_right] using hz

end KahlerExtension
