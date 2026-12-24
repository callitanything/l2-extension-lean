module

public import KahlerExtension.Cutoffs.Distance.Profile
public import KahlerExtension.Foundations.Weak.Phase
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Directional bounds for a cutoff on an intrinsic section

A short-segment argument for Lemma 3.1 of the manuscript. The upper
speed at the starting point bounds distance differences to first order.
The real differential is evaluated in the section, even if the section has
ambient measure zero.
-/

public section

open Filter Set Topology Complex

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If f is real differentiable at x and, for every ε > 0, |f(x + t v) - f(x)| ≤ t (c + ε) for
all small t > 0, then |df(v)| ≤ c at x. -/
theorem abs_fderiv_le_of_ray_bound {f : E → ℝ} {x v : E} {c : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |f (x + t • v) - f x| ≤ t * (c + ε)) :
    |fderiv ℝ f x v| ≤ c := by
  have htend := hf.hasFDerivAt.hasLineDerivAt v |>.tendsto_slope_zero_right
  have htend' : Tendsto (fun t : ℝ => |(f (x + t • v) - f x) / t|)
      (𝓝[>] 0) (𝓝 |fderiv ℝ f x v|) := by
    convert htend.abs using 1; simp [div_eq_mul_inv, mul_comm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply le_of_tendsto htend'
  filter_upwards [hb ε hε, self_mem_nhdsWithin] with t ht ht0
  have htpos : 0 < t := ht0
  rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
  simpa [mul_comm] using ht

/-- At a point x of the open set D where the cutoff is differentiable, a one-sided speed bound
√(2 q) for ρ in the direction v gives (dχ(v))² ≤ 2 q / R². -/
theorem cutoff_fderiv_sq_le {D : Set E} {ρ : E → ℝ} {R : ℝ} {x v : E} {q : ℝ}
    (hD : IsOpen D) (hx : x ∈ D) (hR : 0 < R) (hq : 0 ≤ q)
    (hd : DifferentiableAt ℝ (cutoff D ρ R) x)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * q) + ε)) :
    (fderiv ℝ (cutoff D ρ R) x v) ^ 2 ≤ 2 * (R⁻¹) ^ 2 * q := by
  have hbound : |fderiv ℝ (cutoff D ρ R) x v| ≤ R⁻¹ * Real.sqrt (2 * q) := by
    apply abs_fderiv_le_of_ray_bound hd
    intro ε hε
    have hεR : 0 < ε * R := mul_pos hε hR
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ D := by
      have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      have hm : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ D := by
        apply hc.continuousAt.preimage_mem_nhds
        simpa using hD.mem_nhds hx
      exact eventually_nhdsWithin_of_eventually_nhds (by simpa using hm)
    filter_upwards [hs (ε * R) hεR, hmem, self_mem_nhdsWithin] with t ht htx ht0
    have htpos : 0 < t := ht0
    calc
      |cutoff D ρ R (x + t • v) - cutoff D ρ R x| ≤
          |ρ (x + t • v) - ρ x| / R := cutoff_diff_le hR htx hx
      _ ≤ t * (Real.sqrt (2 * q) + ε * R) / R :=
          div_le_div_of_nonneg_right ht (le_of_lt hR)
      _ = t * (R⁻¹ * Real.sqrt (2 * q) + ε) := by field_simp
  have hsqrt : (Real.sqrt (2 * q)) ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ R⁻¹ * Real.sqrt (2 * q) := by positivity
  have hsquare := (sq_le_sq₀ (abs_nonneg _) hnonneg).2 hbound
  rw [sq_abs, mul_pow, hsqrt] at hsquare
  nlinarith

/-- At a point x of the open set D where the cutoff is differentiable, let ρ have one-sided speed
at most √(2 q(v)) in every direction, with q ≥ 0 and q(a v) = |a|² q(v). Then
|∂χ(v)|² ≤ q(v) / (2 R²) for all v, where ∂χ is the complex-linear part `dzPart` of the
differential. -/
theorem cutoff_dzPart_le {D : Set E} {ρ : E → ℝ} {R : ℝ} {x : E} {q : E → ℝ}
    (hD : IsOpen D) (hx : x ∈ D) (hR : 0 < R)
    (hq : ∀ (a : ℂ) (v : E), q (a • v) = Complex.normSq a * q v)
    (hq0 : ∀ v, 0 ≤ q v) (hd : DifferentiableAt ℝ (cutoff D ρ R) x)
    (hs : ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * q v) + ε)) (v : E) :
    Complex.normSq (dzPart (fderiv ℝ (cutoff D ρ R) x) v) ≤
      (1 / 2 : ℝ) * (R⁻¹) ^ 2 * q v := by
  apply normSq_dzPart_le hq
  intro w
  exact cutoff_fderiv_sq_le hD hx hR (hq0 w) hd (hs w)

end KahlerExtension
