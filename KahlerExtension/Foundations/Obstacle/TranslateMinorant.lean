module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight

/-!
# Symmetric translation with a quadratic penalty

For Lemma 2.2 the parallelogram identity preserves every
quadratic upper constraint with the same penalty.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g f : E → ℝ} {C : ℝ}
  {B : Set (E × ℝ)}

/-- The pointwise maximum of two minorants is a minorant for the same constraints. -/
theorem IsMinorant.max (hf : IsMinorant B C f) (hg : IsMinorant B C g) :
    IsMinorant B C (fun z => max (f z) (g z)) := by
  refine ⟨hf.1.max hg.1, ?_, ?_⟩
  · have hh := hf.2.1.sup hg.2.1
    have heq : (fun z => ((Max.max (f z) (g z) : ℝ) : EReal)) =
        ((fun z => (f z : EReal)) ⊔ fun z => (g z : EReal)) := by
      funext z
      change ((Max.max (f z) (g z) : ℝ) : EReal) = Max.max (f z : EReal) (g z : EReal)
      by_cases h : f z ≤ g z
      · simp [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
      · have h' : g z ≤ f z := le_of_not_ge h
        simp [max_eq_left h', max_eq_left (EReal.coe_le_coe_iff.mpr h')]
    rw [heq]
    exact hh
  · intro z y m hy
    exact max_le (hf.2.2 z y m hy) (hg.2.2 z y m hy)

/-- If `f` is a minorant, then so is the symmetric average `(f (z + h) + f (z - h)) / 2` of its
translates minus the constant `C ‖h‖²`, for the same constraints. -/
theorem IsMinorant.translate_average (hf : IsMinorant B C f) (h : E) :
    IsMinorant B C (fun z => (f (z + h) + f (z - h)) / 2 - C * ‖h‖ ^ 2) := by
  refine ⟨((hf.1.comp (continuous_id.add continuous_const)).add
    (hf.1.comp (continuous_id.sub continuous_const))).div_const 2 |>.sub continuous_const, ?_, ?_⟩
  · have hp := hf.2.1.affine h (ContinuousLinearMap.id ℂ E)
    have hm := hf.2.1.affine (-h) (ContinuousLinearMap.id ℂ E)
    have ha := hp.add hm
    have hs := ha.pos_mul (show (0 : ℝ) < 1 / 2 by norm_num)
    have hc := isPSHOn_const ((-C * ‖h‖ ^ 2 : ℝ) : EReal) (EReal.coe_lt_top _) (univ : Set E)
    have hh := hs.add hc
    simpa [EReal.coe_add, EReal.coe_mul, sub_eq_add_neg, div_eq_mul_inv, add_comm, mul_comm] using hh
  · intro z y m hy
    have h₁ := hf.2.2 (z + h) y m hy
    have h₂ := hf.2.2 (z - h) y m hy
    have hpara := parallelogram_law_with_norm ℂ (z - y) h
    have hsum : ‖z + h - y‖ ^ 2 + ‖z - h - y‖ ^ 2 =
        2 * ‖z - y‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
      have hleft : z + h - y = (z - y) + h := by abel
      have hright : z - h - y = (z - y) - h := by abel
      rw [hleft, hright]
      linarith [hpara]
    have hh := congrArg (fun x : ℝ => C * x) hsum
    dsimp only
    nlinarith

end KahlerExtension
