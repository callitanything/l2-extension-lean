/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Laplacian/Convolution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Laplacian of a convolution

On a finite-dimensional real inner product space, convolution with a locally integrable function
commutes with the Laplacian on `C²` functions with compact support:

`Δ (f ⋆ g) = f ⋆ Δ g`.

Each second directional derivative passes onto `g` by the rule `∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g`
(`HasCompactSupport.fderiv_convolution_right_apply`), and the Laplacian is their sum along an
orthonormal basis (`TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`).

This is how a convolution against a fundamental solution, such as the Newtonian potential, is
shown to solve Poisson's equation: the Laplacian moves onto the smooth compactly supported
factor, where the distributional identity for the kernel applies
(`TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`). For rough `f`, pairing with
`Δφ` and exchanging the integrals instead moves the Laplacian onto the kernel, so that
`-Δ (K ⋆ f) = f` in the sense of distributions
(`TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`).

It is also how a distributional solution of `Δu = v` on an open set `Ω` is regularized: the
Laplacian of the mollification `ρ ⋆ u` at `y` is the pairing of `u` with the Laplacian of the
reflected translate `t ↦ ρ (y - t)` (`TauCeti.reflectTranslateTestFunction`), a test function on
`Ω` when `y - t ∈ Ω` for every `t` in the support of `ρ`. At such points
`Δ (ρ ⋆ u) y = (ρ ⋆ v) y`
(`TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`); when `Ω` is the whole
space, this holds everywhere.

## Main declarations

* `HasCompactSupport.laplacian_convolution_right`: `Δ (f ⋆[L, μ] g) = f ⋆[L, μ] Δ g`.
* `TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`: if `-ΔK = δ` in the sense of
  distributions, then `-Δ (K ⋆ f) = f` for every `C²` function `f` with compact support.
* `TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`: if
  `∫ Δφ (x) K(x - t) dx = -φ t` for every pole `t`, then `∫ Δφ (K ⋆ f) = -∫ φ f` for every
  integrable `f` with compact support.
* `TauCeti.laplacian_reflectTranslateTestFunction`: the Laplacian of the reflected translate
  `t ↦ ρ (y - t)` is `t ↦ Δρ (y - t)`.
* `TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`: if `Δu = v` in the sense
  of distributions on `Ω` and `ρ` is smooth with compact support, then
  `Δ (ρ ⋆ u) y = (ρ ⋆ v) y` whenever `y - t ∈ Ω` for every `t` in the support of `ρ`.
-/

public section

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Convolution Distributions

variable {E E₀ E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E₀} {g : E → E'}

/-- **The Laplacian of a convolution.** If `f` is locally integrable and `g` is `C²` with compact
support, then `Δ (f ⋆ g) = f ⋆ Δ g`. -/
theorem HasCompactSupport.laplacian_convolution_right (L : E₀ →L[ℝ] E' →L[ℝ] F)
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g) :
    Δ (f ⋆[L, μ] g) = f ⋆[L, μ] Δ g := by
  set b := stdOrthonormalBasis ℝ E
  -- The directional derivatives of `g` are again compactly supported, and `C¹`.
  have hdir : ∀ v : E, HasCompactSupport (fun y => fderiv ℝ g y v) ∧
      ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := fun v =>
    ⟨(hcg.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A v) (zero_apply v),
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const⟩
  -- Each second directional derivative of `f ⋆ g` is the convolution of `f` with that of `g`.
  have hterm : ∀ x v, fderiv ℝ (fun y => fderiv ℝ (f ⋆[L, μ] g) y v) x v =
      (f ⋆[L, μ] fun y => fderiv ℝ (fun z => fderiv ℝ g z v) y v) x := fun x v =>
    hcg.fderiv_fderiv_convolution_right_apply L hf hg x v v
  funext x
  have hu : DifferentiableAt ℝ (fderiv ℝ (f ⋆[L, μ] g)) x :=
    ((hcg.contDiff_convolution_right L hf hg).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun t => L (f t) (fderiv ℝ (fun z => fderiv ℝ g z (b i)) (x - t) (b i))) μ := fun i _ =>
    ((hdir (b i)).1.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A (b i))
      (zero_apply _) |>.convolutionExists_right L hf
      (((hdir (b i)).2.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hu, hterm, convolution_def]
  rw [← integral_finsetSum _ hint]
  congr 1 with t
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x - t)), map_sum]

namespace TauCeti

/-- **Convolution with a fundamental solution solves Poisson's equation weakly.** Let `K` be
locally integrable and let `φ` be `C²` with compact support, with `∫ Δφ (x) K(x - t) dx = -φ t`
for every pole `t`, as when `-ΔK = δ` in the sense of distributions. Then for every integrable `f`
with compact support, `∫ Δφ (K ⋆ f) = -∫ φ f`: tested against `φ`, `-Δ (K ⋆ f) = f`. -/
theorem integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    [μ.IsNegInvariant] {K φ f : E → ℝ} (hK : LocallyIntegrable K μ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hΔ : ∀ t, ∫ x, Δ φ x * K (x - t) ∂μ = -φ t) (hf : Integrable f μ)
    (hfc : HasCompactSupport f) :
    ∫ x, Δ φ x * (K ⋆[lsmul ℝ ℝ, μ] f) x ∂μ = -∫ x, φ x * f x ∂μ := by
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian hK hf hfc, ← integral_neg]
  simp_rw [hΔ, mul_neg, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of the reflected translate `t ↦ ρ (y - t)` is the reflected translate of the
Laplacian of `ρ`. -/
@[simp]
theorem laplacian_reflectTranslateTestFunction {Ω : TopologicalSpace.Opens E} (ρ : E → F)
    (y : E) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) (t : E) :
    Δ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t = Δ ρ (y - t) := by
  have hcomp : (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) = fun s ↦ ρ (y - s) := by
    ext s
    simp
  rw [hcomp]
  exact congrFun (laplacian_comp_sub_left ρ y) t

end TauCeti
