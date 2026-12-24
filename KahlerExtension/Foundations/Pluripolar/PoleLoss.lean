module

public import KahlerExtension.Foundations.Plurisubharmonic.SeriesLimit
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A uniformly negative contribution at each index

The series in the capacity criterion of Lemma 2.2 has a
fixed negative bound on each summand at the compact set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- If all terms of a real series are at most -1/8, then its partial sums tend to -∞ in the extended
real numbers. -/
theorem partial_sums_to_bot {v : ℕ → ℝ} (h : ∀ i, v i ≤ -(1 / 8)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (v i : EReal)) atTop (𝓝 ⊥) := by
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 / 8))) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (by norm_num) tendsto_natCast_atTop_atTop
  have hb (n : ℕ) : ∑ i ∈ Finset.range n, (v i : EReal) ≤
      ((n : ℝ) * (-(1 / 8) : ℝ) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul, EReal.coe_add]
      exact add_le_add ih (EReal.coe_le_coe_iff.mpr (h n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (EReal.tendsto_coe_atBot.comp hlin) (fun _ => bot_le) hb

end KahlerExtension
