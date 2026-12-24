module

public import KahlerExtension.Foundations.Levi.LeviContinuous

/-!
# Global Levi control for a compactly supported function

In Lemma 6.1 the upper bound on the cutoff Hessian is chosen
before the direction and the translate. Operator norms avoid
choosing any coordinates on a plane.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Levi form of a twice continuously differentiable function with compact support is at most
`B` ‖v‖² with one constant `B` for all points and directions. -/
theorem compact_levi_bound {θ : E → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z v, leviValue θ z v ≤ B * ‖v‖ ^ 2 := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ θ)) :=
    (hθ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ θ)) := (hc.fderiv ℝ).fderiv ℝ
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ θ) z‖ ≤ C :=
    Continuous.bounded_above_of_compact_support (α := E)
      (E := E →L[ℝ] E →L[ℝ] ℝ) (f := fderiv ℝ (fderiv ℝ θ)) hH hHc
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hCB (z : E) : ‖fderiv ℝ (fderiv ℝ θ) z‖ ≤ B := le_trans (hC z) (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro z v
  have hbound (w : E) : secondReal θ z w ≤ B * ‖w‖ ^ 2 := by
    let H := fderiv ℝ (fderiv ℝ θ) z
    have hh : ‖H w w‖ ≤ (B * ‖w‖) * ‖w‖ := by
      calc
        ‖H w w‖ ≤ ‖H w‖ * ‖w‖ := (H w).le_opNorm w
        _ ≤ (‖H‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _)
        _ ≤ (B * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCB z) (norm_nonneg _))
            (norm_nonneg _)
    have hab : H w w ≤ ‖H w w‖ := le_trans (le_abs_self _) (le_of_eq (Real.norm_eq_abs _).symm)
    dsimp [secondReal]
    dsimp [H] at hh hab
    simpa only [pow_two, mul_assoc] using le_trans hab hh
  have h1 := hbound v
  have h2 := hbound (Complex.I • v)
  simp only [norm_smul, Complex.norm_I, one_mul] at h2
  unfold leviValue
  have hpos : 0 ≤ B * ‖v‖ ^ 2 := mul_nonneg hB (sq_nonneg _)
  linarith

end KahlerExtension
