module

public import KahlerExtension.Foundations.Obstacle.BilinearNorm

/-!
# Lipschitz gradients from a one-sided bound

The Levi sign gives the missing lower bound by applying the
upper estimate in the rotated direction. This works in every
complex dimension in Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E → ℝ} {C : ℝ}

/-- A smooth function with nonnegative Levi form everywhere and centered second differences
bounded above with constant `C ≥ 0` has a derivative that is Lipschitz with constant `2 C`. -/
theorem HasUpperDifference.gradient_bound (h : HasUpperDifference C u)
    (hC : 0 ≤ C) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x v, 0 ≤ leviValue u x v) :
    LipschitzWith ⟨2 * C, by positivity⟩ (fderiv ℝ u) := by
  have hdiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
  apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) hdiff
  intro x
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdiag (v : E) : |fderiv ℝ (fderiv ℝ u) x v v| ≤ 2 * C * ‖v‖ ^ 2 := by
    have h1 := h.second_le hu x v
    have h2 := h.second_le hu x (Complex.I • v)
    have hnorm : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul]; simp
    rw [hnorm] at h2
    have hpos := hp x v
    change 0 ≤ (secondReal u x v + secondReal u x (Complex.I • v)) / 4 at hpos
    change |secondReal u x v| ≤ _
    apply abs_le.mpr
    constructor <;> linarith
  have hh := bilinear_norm_of_diagonal (P := fderiv ℝ (fderiv ℝ u) x)
    (show 0 ≤ 2 * C by positivity) hsym hdiag
  exact_mod_cast hh

end KahlerExtension
