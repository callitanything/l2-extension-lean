module

public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH

/-!
# A barrier for a negative plurisubharmonic exhaustion

The convex increasing function t ↦ −1/t on negative numbers is the
supremum of its tangents. This gives a barrier on the inner sets
used for the regular case of Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : E → ℝ} {D : Set E}

/-- If `u` is a negative continuous plurisubharmonic function on `D`, then `-1 / u` is
plurisubharmonic on `D`. -/
theorem isPSHOn_neg_reciprocal (hu : ContinuousOn u D)
    (hp : IsPSHOn (fun z => (u z : EReal)) D) (hn : ∀ z ∈ D, u z < 0) :
    IsPSHOn (fun z => ((-1 / u z : ℝ) : EReal)) D := by
  let f : E → ℝ := fun z => -1 / u z
  have hf : ContinuousOn f D := by
    apply continuousOn_const.div hu
    intro z hz
    exact ne_of_lt (hn z hz)
  refine ⟨(continuous_coe_real_ereal.continuousOn.comp hf (mapsTo_univ _ _)).upperSemicontinuousOn, ?_, ?_⟩
  · intro z hz
    exact EReal.coe_lt_top _
  · intro x v hd M hM
    have hx : x ∈ D := by simpa using hd 0 (by simp)
    have hxneg := hn x hx
    let a : ℝ := 1 / (u x)^2
    let c : ℝ := -2 / u x
    let g : E → EReal := fun z => (a : EReal) * (u z : EReal) + (c : EReal)
    have ha : 0 < a := one_div_pos.mpr (sq_pos_of_ne_zero (ne_of_lt hxneg))
    have hg : IsPSHOn g D := (hp.pos_mul ha).add (isPSHOn_const (c : EReal) (EReal.coe_lt_top _) D)
    have hle : ∀ z ∈ D, g z ≤ (f z : EReal) := by
      intro z hz
      have hzneg := hn z hz
      have hreal : a * u z + c ≤ f z := by
        dsimp [a, c, f]
        have hpden : 0 < (u x)^2 * (-u z) := mul_pos (sq_pos_of_ne_zero (ne_of_lt hxneg)) (neg_pos.mpr hzneg)
        have hid : ((-1 / u z) - (1 / u x ^ 2 * u z + -2 / u x)) *
            (u x ^ 2 * -u z) = (u z - u x)^2 := by
          field_simp [ne_of_lt hxneg, ne_of_lt hzneg]; ring
        have hh : 0 ≤ ((-1 / u z) - (1 / u x ^ 2 * u z + -2 / u x)) *
            (u x ^ 2 * -u z) := by rw [hid]; exact sq_nonneg _
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hpden)

      simpa only [g, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hreal
    have heq : g x = (f x : EReal) := by
      simp only [g, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      dsimp [a, c, f]
      field_simp; ring
    have hbound : ∀ q : ℂ, ‖q‖ ≤ 1 → g (x + q • v) ≤ (M : EReal) := by
      intro q hq
      exact (hle _ (hd q hq)).trans (hM q hq)
    have hi := hg.2.2 x v hd M hbound
    have hcomp : (∫⁻ q : Circle, deficit M (fun z => (f z : EReal)) (x + (q : ℂ) • v) ∂circleLaw) ≤
        ∫⁻ q : Circle, deficit M g (x + (q : ℂ) • v) ∂circleLaw := by
      apply lintegral_mono
      intro q
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hle _ (hd q (by simp))))
    exact hcomp.trans (by simpa only [deficit, heq] using hi)

end KahlerExtension
