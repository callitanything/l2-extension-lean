module

public import KahlerExtension.Foundations.AffineSection.PlaneBall
public import Mathlib.MeasureTheory.Group.Measure

/-!
# An orthogonal unit vector on a two-plane

Only one directional estimate is used at a time in the proof of
Lemma 6.3. Complete its direction to an orthonormal pair.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In a complex inner product space of dimension two, every vector `a`, also `a = 0`, has a unit
vector orthogonal to it. -/
theorem exists_orthogonal_unit (hd : Module.finrank ℂ E = 2) (a : E) :
    ∃ b : E, ‖b‖ = 1 ∧ ⟪a, b⟫_ℂ = 0 := by
  let P : Submodule ℂ E := ℂ ∙ a
  have hdim : Module.finrank ℂ P ≤ 1 := by
    simpa [P] using (finrank_span_le_card (R := ℂ) ({a} : Set E))
  have hproper : P ≠ ⊤ := by
    intro he
    rw [he, finrank_top, hd] at hdim
    omega
  have hortho : Pᗮ ≠ ⊥ := by
    intro he
    exact hproper ((Submodule.orthogonal_eq_bot_iff).1 he)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hortho
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hvorth : ⟪a, v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvnorm.le),
      inv_mul_cancel₀ (ne_of_gt hvnorm)]
  · rw [← Complex.coe_smul, inner_smul_right, hvorth, mul_zero]

end KahlerExtension
