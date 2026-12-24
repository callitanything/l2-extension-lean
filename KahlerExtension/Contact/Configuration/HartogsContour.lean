module

public import KahlerExtension.Contact.Configuration.CircleDeriv
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A nonvanishing test on a Hartogs figure

Apply Cauchy's formula at a fixed interior point for small
parameters, then continue just this one scalar integral. This is used in the variant of
Lemma 5.6 with exterior division.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology

namespace KahlerExtension

variable {S : Set ℂ} {F : ℂ → ℂ → ℂ} {τ : ℂ}

/-- Let `S` be a connected open set that contains 0. Let F(w, z) be continuous for w ∈ `S` and z
on the unit circle, and holomorphic in w for each fixed z. Suppose that for all w near 0 the
function F(w, ·) is holomorphic on the closed unit disc with F(w, τ) = 1, where τ is a fixed point
of the open disc. Then for every w ∈ `S` the function F(w, ·) is nonzero at some point of the
circle. -/
theorem hartogs_contour (hS : IsOpen S) (hconn : IsPreconnected S) (h0 : 0 ∈ S)
    (hτ : τ ∈ ball (0 : ℂ) 1)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ sphere (0 : ℂ) 1))
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => F w z) S)
    (hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableOn ℂ (F w) (closedBall 0 1) ∧ F w τ = 1) :
    ∀ w ∈ S, ∃ z ∈ sphere (0 : ℂ) 1, F w z ≠ 0 := by
  have hne (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z - τ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    subst z
    have hb := mem_ball.mp hτ
    have hq := mem_sphere.mp hz
    linarith
  let H : ℂ → ℂ → ℂ := fun w z => (z - τ)⁻¹ * F w z
  have hH : ContinuousOn (Function.uncurry H) (S ×ˢ sphere (0 : ℂ) 1) := by
    apply ((continuousOn_snd.sub continuousOn_const).inv₀ ?_).mul hc
    intro p hp
    exact hne p.2 hp.2
  have hHd : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => H w z) S := by
    intro z hz
    exact (hd z hz).const_mul _
  have hI : DifferentiableOn ℂ (fun w => ∮ z in C(0, 1), H w z) S :=
    circle_parameter_differentiable hS hH hHd
  have hloc : (fun w => ∮ z in C(0, 1), H w z) =ᶠ[𝓝 (0 : ℂ)]
      (fun _ => (2 * Real.pi * Complex.I : ℂ)) := by
    filter_upwards [hsmall] with w ⟨hfw, hval⟩
    have hh := hfw.circleIntegral_sub_inv_smul hτ
    simpa [H, smul_eq_mul, hval] using hh
  have hall := (hI.analyticOnNhd hS).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hconn h0 hloc
  intro w hw
  by_contra hbad
  push Not at hbad
  have hz : (∮ z in C(0, 1), H w z) = 0 := by
    have hzero : EqOn (H w) (fun _ => (0 : ℂ)) (sphere 0 1) := by
      intro z hz
      simp [H, hbad z hz]
    rw [circleIntegral.integral_congr (by norm_num) hzero]
    simp [circleIntegral]
  have he := hall hw
  dsimp only at he
  rw [hz] at he
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact hn he.symm

end KahlerExtension
