module

public import KahlerExtension.Foundations.Plurisubharmonic.Deficit

/-!
# Positive scalar multiples of a plurisubharmonic function

The coefficients for poles on a countable union in Lemma 6.1
are strictly positive real numbers.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {ψ : E → EReal}

private theorem scale_lt_real {a : ℝ} (ha : 0 < a) (x : EReal) (b : ℝ) :
    (a : EReal) * x < (b : EReal) ↔ x < ((b / a : ℝ) : EReal) := by
  cases x <;> simp [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha,
    ← EReal.coe_mul, lt_div_iff₀ ha, mul_comm]

private theorem scale_le_real {a : ℝ} (ha : 0 < a) (x : EReal) (b : ℝ) :
    (a : EReal) * x ≤ (b : EReal) ↔ x ≤ ((b / a : ℝ) : EReal) := by
  cases x <;> simp [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha,
    ← EReal.coe_mul, le_div_iff₀ ha, mul_comm]

/-- A plurisubharmonic function multiplied by a real constant `a > 0` is plurisubharmonic. -/
theorem IsPSHOn.pos_mul (h : IsPSHOn ψ U) {a : ℝ} (ha : 0 < a) :
    IsPSHOn (fun z => (a : EReal) * ψ z) U := by
  have haE : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha
  have hupper : UpperSemicontinuousOn (fun z => (a : EReal) * ψ z) U := by
    intro z hz b hb
    obtain ⟨m, hm, hmb⟩ := EReal.exists_between_coe_real hb
    have hh := h.1 z hz ((m / a : ℝ) : EReal) ((scale_lt_real ha (ψ z) m).mp hm)
    filter_upwards [hh] with x hx
    exact lt_trans ((scale_lt_real ha (ψ x) m).mpr hx) hmb
  have hfin : ∀ z ∈ U, (a : EReal) * ψ z < ⊤ := by
    intro z hz
    apply lt_top_iff_ne_top.mpr
    apply (EReal.mul_ne_top _ _).mpr
    exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inl haE.le,
      Or.inl (EReal.coe_ne_top _), Or.inr (ne_of_lt (h.2.1 z hz))⟩
  refine ⟨hupper, hfin, ?_⟩
  intro x v hd M hM
  have hM' : ∀ q : ℂ, ‖q‖ ≤ 1 → ψ (x + q • v) ≤ ((M / a : ℝ) : EReal) := by
    intro q hq
    exact (scale_le_real ha _ M).mp (hM q hq)
  have hb := h.2.2 x v hd (M / a) hM'
  have hdef (z : E) : deficit M (fun z => (a : EReal) * ψ z) z =
      ENNReal.ofReal a * deficit (M / a) ψ z := by
    unfold deficit
    have hM : (a : EReal) * ((M / a : ℝ) : EReal) = (M : EReal) := by
      rw [← EReal.coe_mul]
      congr 1
      field_simp
    rw [← hM, ← EReal.mul_sub_of_nonneg_of_ne_top haE.le (EReal.coe_ne_top _),
      EReal.toENNReal_mul haE.le, EReal.real_coe_toENNReal]
  simp_rw [hdef]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left hb (zero_le)

end KahlerExtension
