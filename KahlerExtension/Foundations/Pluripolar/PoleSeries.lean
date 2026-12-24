module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Partial sums for a pole function

In the countable union argument of Lemma 6.1, a single finite
point controls the partial sums from below. A single pole forces
all subsequent partial sums at that point to be minus infinity.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} {g : ℕ → E → EReal} {y : E}

/-- If the n-th term of a series of extended real numbers is at least -2⁻ⁿ for every n, then all
partial sums are at least -2. -/
theorem pole_series_lower_bound (hy : ∀ n : ℕ, ((-((1 / 2 : ℝ) ^ n) : ℝ) : EReal) ≤ g n y) (n : ℕ) :
    ((-2 : ℝ) : EReal) ≤ ∑ i ∈ Finset.range n, g i y := by
  have hbound (n : ℕ) :
      ((-2 + 2 * ((1 / 2 : ℝ) ^ n) : ℝ) : EReal) ≤
        ∑ i ∈ Finset.range n, g i y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hadd := add_le_add ih (hy n)
      have heq : (-2 + 2 * ((1 / 2 : ℝ) ^ (n + 1))) =
          (-2 + 2 * ((1 / 2 : ℝ) ^ n)) + -((1 / 2 : ℝ) ^ n) := by
        rw [pow_succ]
        ring
      rw [heq, EReal.coe_add]
      exact hadd
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hc : ((-2 : ℝ) : EReal) ≤ ((-2 + 2 * ((1 / 2 : ℝ) ^ n) : ℝ) : EReal) := by
    exact_mod_cast (show (-2 : ℝ) ≤ -2 + 2 * ((1 / 2 : ℝ) ^ n) by linarith)
  exact hc.trans (hbound n)

/-- If one term of a series of extended real numbers is -∞, then all sufficiently long partial sums
are -∞. -/
theorem pole_series_at_pole {m : ℕ} (hm : g m y = ⊥) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g i y) = ⊥ := by
  filter_upwards [eventually_gt_atTop m] with n hn
  have hmem : m ∈ Finset.range n := Finset.mem_range.mpr hn
  rw [← Finset.sum_erase_add (Finset.range n) (fun i => g i y) hmem, hm, EReal.add_bot]

end KahlerExtension
