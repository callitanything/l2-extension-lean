module

public import KahlerExtension.Foundations.Levi.LocalLevi
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Euclidean reference form

Lemma 5.6 uses the constant Levi form of a translated squared
norm, with no factor of two in complex coordinates.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Levi form of the squared distance to a point `a` is ‖w‖² at every point in every direction
`w`. -/
theorem leviValue_norm_sub_sq (a x w : E) :
    leviValue (fun z => ‖z - a‖ ^ 2) x w = ‖w‖ ^ 2 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hfirst : fderiv ℝ (fun z : E => ‖z - a‖ ^ 2) =
      fun z => (2 : ℝ) • innerSL ℝ (z - a) := by
    funext z
    have h := ((hasFDerivAt_id z).sub_const a).norm_sq
    simpa [two_smul] using h.fderiv
  have hsecond : fderiv ℝ (fderiv ℝ (fun z : E => ‖z - a‖ ^ 2)) x =
      (2 : ℝ) • (innerSL ℝ (E := E)) := by
    rw [hfirst]
    have h := ((innerSL ℝ (E := E)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_smul (2 : ℝ)
    have he : (fun z : E => (2 : ℝ) • innerSL ℝ (z - a)) =
        (2 : ℝ) • ((innerSL ℝ (E := E)) ∘ fun z => z - a) := by
      funext z
      rfl
    rw [he]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv
  simp only [leviValue, secondReal, hsecond, smul_apply, smul_eq_mul]
  change (2 * inner ℝ w w + 2 * inner ℝ (Complex.I • w) (Complex.I • w)) / 4 = ‖w‖ ^ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul]
  simp
  ring


end KahlerExtension
