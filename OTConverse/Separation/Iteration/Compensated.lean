module

public import OTConverse.Separation.Iteration.ScaledBump

/-!
# Compensation of negative Levi forms

At each step choose a coefficient using a lower bound for the Levi form of the preceding
partial sum. The next bump supplies the required positive contribution on the old
exceptional set outside the new one.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- A positive coefficient that dominates the negative Levi form of a smooth compactly
supported function. -/
def leviCompensator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) : ℝ :=
  if h : ContDiff ℝ 2 f ∧ HasCompactSupport f then
    Classical.choose (compact_levi_lower h.1 h.2) + 1
  else 1

/-- The chosen coefficient is positive. -/
theorem leviCompensator_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) : 0 < leviCompensator f := by
  unfold leviCompensator
  split
  next h =>
    have hh := (Classical.choose_spec (compact_levi_lower h.1 h.2)).1
    linarith
  next => norm_num

/-- The chosen coefficient gives a global Levi lower bound. -/
theorem leviCompensator_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x v : E) :
    -(leviCompensator f * ‖v‖ ^ 2) ≤ leviValue f x v := by
  have h := Classical.choose_spec (compact_levi_lower hf hc)
  unfold leviCompensator
  rw [dite_eq_left ⟨hf, hc⟩]
  nlinarith [h.2 x v, sq_nonneg ‖v‖]

/-- The partial sums in the additive compensation construction. -/
def compensatedPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => g 0
  | j + 1 => fun x => compensatedPartial g j x + leviCompensator (compensatedPartial g j) * g (j + 1) x

/-- Every compensated partial sum is smooth and compactly supported. -/
theorem compensatedPartial_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j)) :
    ∀ j, ContDiff ℝ ∞ (compensatedPartial g j) ∧ HasCompactSupport (compensatedPartial g j) := by
  intro j
  induction j with
  | zero => exact ⟨hg 0, hc 0⟩
  | succ j ih =>
    constructor
    · exact ih.1.add (contDiff_const.mul (hg (j + 1)))
    · have hm : HasCompactSupport (fun x => leviCompensator (compensatedPartial g j) * g (j + 1) x) := by
        exact (hc (j + 1)).mul_left
      exact ih.2.add hm

/-- Each compensated partial sum has nonnegative Levi form off the current defect set,
provided the next bump has a unit positive bound on the preceding defect outside its own. -/
theorem compensatedPartial_levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (T : ℕ → Set E) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j))
    (haway : ∀ j x, x ∉ T j → ∀ v, 0 ≤ leviValue (g j) x v)
    (hcover : ∀ j x, x ∈ T j → x ∉ T (j + 1) →
      ∀ v, ‖v‖ ^ 2 ≤ leviValue (g (j + 1)) x v) :
    ∀ j x, x ∉ T j → ∀ v, 0 ≤ leviValue (compensatedPartial g j) x v := by
  intro j
  induction j with
  | zero => exact haway 0
  | succ j ih =>
    intro x hx v
    have hreg := compensatedPartial_regular g hg hc j
    have hcoeff := leviCompensator_pos (compensatedPartial g j)
    have hsum := leviValue_add (p := x) (hreg.1.of_le (by simp)).contDiffAt
      ((contDiff_const : ContDiff ℝ 2 (fun _ : E => leviCompensator (compensatedPartial g j))).mul
        ((hg (j + 1)).of_le (by simp))).contDiffAt v
    have hmul := leviValue_const_mul (p := x) (leviCompensator (compensatedPartial g j))
      ((hg (j + 1)).of_le (by simp)).contDiffAt v
    change 0 ≤ leviValue (fun x => compensatedPartial g j x +
      leviCompensator (compensatedPartial g j) * g (j + 1) x) x v
    rw [hsum, hmul]
    by_cases hprev : x ∈ T j
    · have hlow := leviCompensator_lower (hreg.1.of_le (by simp)) hreg.2 x v
      have hpos := hcover j x hprev hx v
      nlinarith [mul_nonneg hcoeff.le (sub_nonneg.mpr hpos)]
    · have hp := ih x hprev v
      have hn := haway (j + 1) x hx v
      nlinarith [mul_nonneg hcoeff.le hn]

end OTConverse
