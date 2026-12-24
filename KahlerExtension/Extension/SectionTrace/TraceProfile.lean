module

public import KahlerExtension.Foundations.Plane.Cubic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A radial profile positive up to its outer radius

Choose the exponent so the trace on the section is nonnegative
outside the inner ball in the argument for Lemma 7.1.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {a R : ℝ} {m : ℕ}

/-- The argument is squared distance to a point of the section. -/
def traceProfile (a R t : ℝ) : ℝ :=
  positiveCube (Real.exp (-a * t) - Real.exp (-a * R ^ 2))

/-- The function `traceProfile a R` of one real variable is C². -/
theorem traceProfile_contDiff (a R : ℝ) : ContDiff ℝ 2 (traceProfile a R) := by
  unfold traceProfile
  exact positiveCube_contDiff.comp ((contDiff_const.mul contDiff_id).exp.sub contDiff_const)

/-- For a ≥ 0, t ≥ 0 and m ≤ a t, the profile f = `traceProfile a R` satisfies m f'(t) + t f''(t)
≥ 0. By `radial_levi_trace` this expression is the Levi trace of f(|·|²) at the points with |z|² =
t. -/
theorem traceProfile_sign (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) (hm : (m : ℝ) ≤ a * t) :
    0 ≤ (m : ℝ) * deriv (traceProfile a R) t +
      t * deriv (deriv (traceProfile a R)) t := by
  let f : ℝ → ℝ := fun t => Real.exp (-a * t) - Real.exp (-a * R ^ 2)
  let v : ℝ → ℝ := fun t => Real.exp (-a * t)
  have hv (s : ℝ) : HasDerivAt v (-a * v s) s := by
    dsimp [v]
    convert ((hasDerivAt_id s).const_mul (-a)).exp using 1 <;> simp [mul_comm]
  have hf (s : ℝ) : HasDerivAt f (-a * v s) s := by
    exact (hv s).sub_const _
  have hfirst (s : ℝ) : HasDerivAt (traceProfile a R)
      (deriv positiveCube (f s) * (-a * v s)) s := by
    have h := (positiveCube_deriv (f s)).comp s (hf s)
    change HasDerivAt (positiveCube ∘ f) _ s
    rw [(positiveCube_deriv (f s)).deriv]
    exact h
  have hfirstEq : deriv (traceProfile a R) =
      fun s => deriv positiveCube (f s) * (-a * v s) := by
    funext s
    exact (hfirst s).deriv
  have hsecond (s : ℝ) : HasDerivAt (deriv (traceProfile a R))
      ((6 * max (f s) 0) * (-a * v s) * (-a * v s) +
        deriv positiveCube (f s) * (a ^ 2 * v s)) s := by
    rw [hfirstEq]
    have h1 := (positiveCube_second (f s)).comp s (hf s)
    have h2 := (hv s).const_mul (-a)
    have hh := h1.mul h2
    convert hh using 1
    · funext z
      rfl
    · simp only [Function.comp_apply]
      ring
  have hderiv : deriv (traceProfile a R) t = 3 * max (f t) 0 ^ 2 * (-a * v t) := by
    rw [(hfirst t).deriv, (positiveCube_deriv (f t)).deriv]
  have hderiv2 : deriv (deriv (traceProfile a R)) t =
      6 * max (f t) 0 * (a * v t) ^ 2 + 3 * max (f t) 0 ^ 2 * a ^ 2 * v t := by
    rw [(hsecond t).deriv, (positiveCube_deriv (f t)).deriv]
    ring
  rw [hderiv, hderiv2]
  have hv0 : 0 ≤ v t := (Real.exp_pos _).le
  have hu0 : 0 ≤ max (f t) 0 := le_max_right _ _
  have h1 : 0 ≤ 3 * max (f t) 0 ^ 2 * a * v t * (a * t - (m : ℝ)) := by
    positivity
  have h2 : 0 ≤ 6 * t * max (f t) 0 * (a * v t) ^ 2 := by positivity
  nlinarith

end KahlerExtension
