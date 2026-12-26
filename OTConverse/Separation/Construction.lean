module

public import OTConverse.Separation.Iteration
public import OTConverse.Separation.PolarCovers
public import OTConverse.Separation.Punctured
public import OTConverse.Separation.UniformCover

/-!
# A smooth plurisubharmonic function with no extension to a ball

In the construction for Theorem 1.5 we can prescribe a radius depending on
the number of discs in each covering. Exponential decay in that number,
with arbitrarily large exponents, makes every line section polar.
-/

public section

noncomputable section

open Set Metric Module KahlerExtension
open scoped ContDiff

namespace OTConverse

/-- The geometric and analytic parts of Theorem 1.5. The function is smooth
and plurisubharmonic even on the full complement of the compact set. -/
theorem exists_polar_bump (n : ℕ) (hn : 2 ≤ n) :
    let E := EuclideanSpace ℂ (Fin n)
    ∃ (A : Set E) (u : E → ℝ), IsCompact A ∧ A.Nonempty ∧ A ⊆ ball 0 2 ∧
      (∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), IsPolar (sectionMap a L ⁻¹' A)) ∧
      ContDiffOn ℝ ∞ u Aᶜ ∧ IsPSHOn (fun x => (u x : EReal)) Aᶜ ∧
      (¬ ∃ ψ : E → EReal, IsPSHOn ψ (ball 0 3) ∧
        EqOn ψ (fun x => (u x : EReal)) (ball 0 3 \ A)) ∧
      IsBoundedDomain (ball 0 3 \ A) ∧ Presentation (ball 0 3 \ A) (ball 0 3) A := by
  let E := EuclideanSpace ℂ (Fin n)
  have hdim : 2 ≤ finrank ℂ E := by simpa [E] using hn
  let : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ E)
  obtain ⟨A, u, hc, hs, h0, hcov, hsm, hp, hu, hz⟩ :=
    exists_singular_bump_of_covers hn coverRadius coverRadius_pos
      (fun hX hfin r hr => uniform_line_cover hX hfin r hr)
  have hpol := polar_sections_of_covers hc.isBounded hcov
  have hno := no_extension_of_bump hs h0 hu hz
  refine ⟨A, u, hc, ?_, hs, hpol, hsm, hp, hno, presentation_ball_sdiff hc hs h0 hpol⟩
  by_contra h
  exact hno ⟨_, hp.mono (fun x _ hx => h ⟨x, hx⟩), fun _ _ => rfl⟩

end OTConverse
