module

public import KahlerExtension.Foundations.AffineSection.PlaneOrth

/-!
# Orthogonal coordinates for a spherical shell

For a given center, choose a complex direction orthogonal to it. The whole boundary circle
then lies on a single sphere about the origin, so an upper bound on a spherical shell
controls the value at the center.
-/

public section
noncomputable section

open Metric Set Filter Topology Module KahlerExtension
open scoped InnerProductSpace

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- In complex dimension at least two, every vector has an orthogonal unit vector. -/
theorem exists_orthogonal_unit_of_two_le (hd : 2 ≤ finrank ℂ E) (a : E) :
    ∃ b : E, ‖b‖ = 1 ∧ ⟪a, b⟫_ℂ = 0 := by
  let P : Submodule ℂ E := ℂ ∙ a
  have hdim : finrank ℂ P ≤ 1 := by
    simpa [P] using (finrank_span_le_card (R := ℂ) ({a} : Set E))
  have hproper : P ≠ ⊤ := by
    intro he
    rw [he, finrank_top] at hdim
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

omit [FiniteDimensional ℂ E] in
/-- Every vector is a nonnegative real multiple of a unit vector with an orthogonal unit vector. -/
theorem exists_unit_orthogonal_frame (hd : 2 ≤ finrank ℂ E) (p : E) :
    ∃ w v : E, ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪w, v⟫_ℂ = 0 ∧ p = ‖p‖ • w := by
  by_cases hp : p = 0
  · obtain ⟨w, hw, _⟩ := exists_orthogonal_unit_of_two_le hd (0 : E)
    obtain ⟨v, hv, huv⟩ := exists_orthogonal_unit_of_two_le hd w
    refine ⟨w, v, hw, hv, huv, ?_⟩
    simp [hp]
  · let w : E := (‖p‖⁻¹ : ℝ) • p
    have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)), inv_mul_cancel₀ hp0]
    obtain ⟨v, hv, huv⟩ := exists_orthogonal_unit_of_two_le hd w
    refine ⟨w, v, hw, hv, huv, ?_⟩
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hp0, one_smul]

omit [FiniteDimensional ℂ E] in
/-- Orthogonal unit vectors give a Pythagorean formula for a complex disc. -/
theorem norm_sq_orthogonal_disc {w v : E} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪w, v⟫_ℂ = 0) (t : ℝ) (ζ : ℂ) :
    ‖t • w + ζ • v‖ ^ 2 = t ^ 2 + ‖ζ‖ ^ 2 := by
  have ho : ⟪t • w, ζ • v⟫_ℂ = 0 := by
    rw [← Complex.coe_smul, inner_smul_left, inner_smul_right, horth]
    simp
  simp only [pow_two]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, norm_smul, norm_smul, hw, hv]
  simp [Real.norm_eq_abs]

end OTConverse
