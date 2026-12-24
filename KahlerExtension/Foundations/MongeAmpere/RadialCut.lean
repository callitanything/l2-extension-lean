module

public import KahlerExtension.Foundations.Weak.Kernel
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The radial cutoff and the support of its derivative

The compact level set of Lemma 6.1 fits inside a smaller
concentric ball. A radial cutoff has the required plateau.
-/

public section

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- For 0 < a < r there is a smooth function with compact support in the open ball of radius `r`
about `p`, with values in [0, 1], that equals 1 on the closed ball of radius `a`. The support of its
derivative contains only points at distance at least `a` from `p`. -/
theorem radial_cutoff (p : E) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ ball p r ∧ (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧
      EqOn θ (fun _ => 1) (closedBall p a) ∧
      ∀ z ∈ tsupport (fderiv ℝ θ), a ≤ dist z p := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let b : ContDiffBump p := ⟨a, (a + r) / 2, ha, by linarith⟩
  have hsub : tsupport (fderiv ℝ b) ⊆ (ball p a)ᶜ := by
    apply closure_minimal ?_ isOpen_ball.isClosed_compl
    intro z hz hzball
    have he := (b.eventuallyEq_one_of_mem_ball hzball).fderiv_eq (𝕜 := ℝ)
    have hz0 : fderiv ℝ b z = 0 := by simpa using he
    exact hz hz0
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · rw [b.tsupport_eq]
    apply closedBall_subset_ball
    dsimp [b]
    linarith
  · intro z
    exact ⟨b.nonneg, b.le_one⟩
  · intro z hz
    exact b.one_of_mem_closedBall hz
  · intro z hz
    have hz' := hsub hz
    simpa [mem_ball, not_lt] using hz'

end KahlerExtension
