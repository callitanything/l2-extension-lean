module

public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact

/-!
# Normalizing a summand for a countable union

The positive coefficient can be chosen so the summand is nonpositive
on a fixed compact set and is as close to zero as required at a
prescribed finite point. This implements a step of Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : E → EReal}

/-- Let ψ be plurisubharmonic on `E` and finite at `y`. For every compact set `S` and every b > 0
there is a plurisubharmonic function on `E` that is nonpositive on `S`, is at least -b at `y`, and
equals -∞ wherever ψ does. -/
theorem IsPSHOn.normalize_summand (h : IsPSHOn ψ univ)
    {y : E} (hy : ψ y ≠ ⊥) {S : Set E} (hS : IsCompact S)
    {b : ℝ} (hb : 0 < b) :
    ∃ g : E → EReal, IsPSHOn g univ ∧ (∀ z ∈ S, g z ≤ 0) ∧
      ((-b : ℝ) : EReal) ≤ g y ∧ (∀ z, ψ z = ⊥ → g z = ⊥) := by
  obtain ⟨M, _, hM⟩ := h.compact_bound (hS.insert y) (subset_univ _)
  have hyM : ψ y ≤ (M : EReal) := hM y (mem_insert y S)
  have hyreal : ((ψ y).toReal : EReal) = ψ y :=
    EReal.coe_toReal (ne_of_lt (h.2.1 y (mem_univ y))) hy
  have hybound : (ψ y).toReal ≤ M := by
    have hh : ((ψ y).toReal : EReal) ≤ (M : EReal) := hyreal ▸ hyM
    exact_mod_cast hh
  let d : ℝ := M - (ψ y).toReal
  have hd : 0 ≤ d := sub_nonneg.mpr hybound
  let c : ℝ := b / (d + 1)
  have hc : 0 < c := div_pos hb (by linarith)
  let f : E → EReal := fun z => ψ z + ((-M : ℝ) : EReal)
  have hf : IsPSHOn f univ :=
    h.add (isPSHOn_const ((-M : ℝ) : EReal) (EReal.coe_lt_top _) univ)
  refine ⟨fun z => (c : EReal) * f z, hf.pos_mul hc, ?_, ?_, ?_⟩
  · intro z hz
    have hzM : ψ z ≤ (M : EReal) := hM z (mem_insert_of_mem y hz)
    have hnon : f z ≤ 0 := by
      change ψ z - (M : EReal) ≤ 0
      exact EReal.sub_nonpos.mpr hzM
    exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr hc.le) hnon
  · have hcd : c * (d + 1) = b := by
      dsimp [c]
      exact div_mul_cancel₀ b (by linarith)
    have hre : -b ≤ c * ((ψ y).toReal - M) := by
      dsimp [d] at hcd hd
      nlinarith
    have hfy : f y = (((ψ y).toReal - M : ℝ) : EReal) := by
      calc
        f y = ((ψ y).toReal : EReal) + ((-M : ℝ) : EReal) := by
          dsimp [f]
          rw [hyreal]
        _ = _ := by rw [← EReal.coe_add]; simp [sub_eq_add_neg]
    change ((-b : ℝ) : EReal) ≤ (c : EReal) * f y
    rw [hfy, ← EReal.coe_mul]
    exact_mod_cast hre
  · intro z hz
    dsimp [f]
    rw [hz]
    simp [EReal.coe_mul_bot_of_pos hc]

end KahlerExtension
