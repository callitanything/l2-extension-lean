module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A twice differentiable positive part

The profile in Lemma 6.1 has zero first and second derivatives at
the joining point. Both derivatives are nonnegative.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

/-- The convex profile used in Lemma 6.1. -/
def positiveCube (s : ℝ) : ℝ := max s 0 ^ 3

private theorem maxPow_deriv (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ n) (n * max s 0 ^ (n - 1)) s := by
  by_cases hs : s = 0
  · subst s
    have hn' : n - 1 ≠ 0 := by omega
    have hp : HasDerivWithinAt (fun x : ℝ => max x 0 ^ n) 0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun x : ℝ => x ^ n) 0 0 := by
        simpa [hn'] using hasDerivAt_pow n (0 : ℝ)
      apply hd.hasDerivWithinAt.congr
      · intro x hx
        simp [max_eq_left hx]
      · simp
    have hm : HasDerivWithinAt (fun x : ℝ => max x 0 ^ n) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        simp [max_eq_right hx, ne_of_gt (by omega : 0 < n)]
      · simp [ne_of_gt (by omega : 0 < n)]
    have h := hm.union hp
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa [hn'] using h
  · rcases lt_or_gt_of_ne hs with hs | hs
    · have h := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (show
        (fun x : ℝ => max x 0 ^ n) =ᶠ[𝓝 s] (fun _ => 0) from by
          filter_upwards [eventually_lt_nhds hs] with x hx
          simp [max_eq_right hx.le, ne_of_gt (by omega : 0 < n)])
      simpa [max_eq_right hs.le, ne_of_gt (by omega : 0 < n - 1)] using h
    · have h := (hasDerivAt_pow n s).congr_of_eventuallyEq (show
        (fun x : ℝ => max x 0 ^ n) =ᶠ[𝓝 s] (fun x => x ^ n) from by
          filter_upwards [eventually_gt_nhds hs] with x hx
          simp [max_eq_left hx.le])
      simpa [max_eq_left hs.le] using h

/-- The derivative of max(s, 0)³ is 3 max(s, 0)². -/
theorem positiveCube_deriv (s : ℝ) :
    HasDerivAt positiveCube (3 * max s 0 ^ 2) s := by
  change HasDerivAt (fun x : ℝ => max x 0 ^ 3) (3 * max s 0 ^ 2) s
  simpa using maxPow_deriv 3 (by norm_num) s

/-- The second derivative of max(s, 0)³ is 6 max(s, 0). -/
theorem positiveCube_second (s : ℝ) :
    HasDerivAt (deriv positiveCube) (6 * max s 0) s := by
  have heq : deriv positiveCube = fun x => 3 * max x 0 ^ 2 := by
    funext x
    exact (positiveCube_deriv x).deriv
  rw [heq]
  convert (maxPow_deriv 2 (by norm_num) s).const_mul 3 using 1; simp; ring

/-- The function max(s, 0)³ is twice continuously differentiable. -/
theorem positiveCube_contDiff : ContDiff ℝ 2 positiveCube := by
  have hdiff : Differentiable ℝ positiveCube := fun x => (positiveCube_deriv x).differentiableAt
  have hdiff' : Differentiable ℝ (deriv positiveCube) := fun x => (positiveCube_second x).differentiableAt
  have hderiv : deriv (deriv positiveCube) = fun x => 6 * max x 0 := by
    funext x
    exact (positiveCube_second x).deriv
  have hcont : Continuous (deriv (deriv positiveCube)) := by
    rw [hderiv]
    exact continuous_const.mul (continuous_id.max continuous_const)
  have hcd1 : ContDiff ℝ 1 (deriv positiveCube) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff', by simp, ?_⟩
    exact contDiff_zero.mpr hcont
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hcd1⟩

end KahlerExtension
