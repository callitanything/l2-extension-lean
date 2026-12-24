/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/LeviForm/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Extend
public import TauCeti.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.LinearAlgebra.Complex.LeviForm

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# The Levi form of a real function on a complex vector space

For a real-valued function `f` on a complex normed space `V`, the **Levi form** of `f` at `x` is
the Levi form `LinearMap.BilinForm.leviForm` of its real second derivative `D²f(x)`:
the sesquilinear form `leviForm f x` whose real and imaginary parts are

`Re (leviForm f x v w) = (D²f(x)(v, w) + D²f(x)(I • v, I • w)) / 4`,
`Im (leviForm f x v w) = (D²f(x)(I • v, w) - D²f(x)(v, I • w)) / 4`.

In holomorphic coordinates `z_j = x_j + I y_j` with coordinate vectors `e_j`, its matrix entries
are the Wirtinger second derivatives, with the arguments reversed: for `C²` `f`,
`leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. For `C²` `f` its diagonal value
`leviForm f x v v` is the real number `(D²f(x)(v, v) + D²f(x)(I • v, I • v)) / 4`. Unlike the
real Hessian, which is intrinsic only at critical points, the Levi form transforms as a Hermitian
form under holomorphic changes of variables at every point. Positive definiteness of the Levi form
is strict plurisubharmonicity.

This file gives the calculus of the Levi form: its value on the diagonal in terms of the Hessian
quadratic form, Hermitian symmetry, the sum rule, the product rule, the rule for post-composition
with a function of one real variable, invariance under holomorphic maps, and the vanishing of the
Levi form of the real part of a holomorphic function.

It also shows that strict positivity of the Levi form survives small `C²` perturbations. The
real part of the Levi diagonal moves by at most `‖D²g(y) - D²f(x)‖ ‖v‖² / 2` when `(f, x)` is
replaced by `(g, y)`. On a finite-dimensional space a Levi form which depends continuously on
the point and is positive definite at every point of a compact set has a uniform lower bound
`c ‖v‖²` there, and the set of continuous bilinear forms with positive definite Levi form is open.
Consequently, for `f` whose second derivative is continuous on a set `U`, strict Levi positivity
of `f` on `U` is open in the fine (Whitney) `C²` topology: it survives every perturbation whose
second derivative stays within a continuous positive tolerance `ε(x)` of that of `f`.

Finally, it gives the inertia of a Levi flat function, such as the real part of a holomorphic
function.

## Main definitions

* `TauCeti.leviForm f x`: the Levi form of `f : V → ℝ` at `x`.
* `TauCeti.imLeviFormCLM f x`: the imaginary part of the Levi form of `f` at `x`, as a continuous
  real bilinear form.

## Main results

* `ContinuousAt.leviForm_apply`: the Levi form on fixed vectors is continuous wherever the second
  derivative is.
* `TauCeti.leviForm_apply_self`: the diagonal of the Levi form is one quarter of
  `Hess f(v, v) + Hess f(I • v, I • v)`.
* `TauCeti.re_leviForm_nonpos_of_isLocalMax`: at a local maximum, the Levi form is nonpositive
  on every diagonal.
* `TauCeti.isSymm_leviForm`: the Levi form of a `C²` function is Hermitian.
* `TauCeti.leviForm_add`, `TauCeti.leviForm_sum`, `TauCeti.leviForm_neg`,
  `TauCeti.leviForm_smul`: the Levi form is real linear in the function.
* `TauCeti.imLeviFormCLM_add`, `TauCeti.imLeviFormCLM_neg`, `TauCeti.imLeviFormCLM_smul`: so is
  its imaginary part.
* `TauCeti.leviForm_const`: the Levi form vanishes on constants.
* `TauCeti.leviForm_I_smul_I_smul`: the Levi form is invariant under `I • ·` in both arguments.
* `TauCeti.leviForm_mul_apply`: the product rule
  `L(f g) = f L g + g L f + (conj (∂f) ⊗ ∂g + conj (∂g) ⊗ ∂f)`.
* `TauCeti.leviForm_scalar_comp_apply`: the composition rule
  `L(φ ∘ f) = φ'(f) L f + φ''(f) conj (∂f) ⊗ ∂f`, and
  `TauCeti.le_re_leviForm_scalar_comp_apply_self`: where `φ'' ≥ 0`, the diagonal of `L(φ ∘ f)`
  dominates `φ'(f)` times the diagonal of `L f`.
* `TauCeti.leviForm_comp_apply`: invariance under holomorphic maps,
  `L(f ∘ g)(v, w) = L f(Dg v, Dg w)`; in particular the Levi form transforms as a Hermitian form
  under holomorphic changes of coordinates.
* `TauCeti.hessianQuadraticForm_re`, `TauCeti.leviForm_re_eq_zero`: the real Hessian of the real
  part of a holomorphic function is the real part of its complex Hessian, and its Levi form
  vanishes (it is pluriharmonic).
* `TauCeti.leviForm_log_norm_sq_eq_zero`: `log ‖g‖²` is pluriharmonic where the holomorphic
  function `g` does not vanish.
* `TauCeti.leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq`: a holomorphic map carries the
  Levi form of `ψ` to that of `φ` when its pullback of `φ` is `ψ + log ‖h‖²` for a holomorphic,
  nonvanishing `h`.
* `TauCeti.abs_re_leviForm_apply_self_sub_le`: the Levi diagonal is Lipschitz in the second
  derivative, with constant `‖v‖² / 2`.
* `IsCompact.exists_pos_mul_sq_norm_le_re_leviForm`: a continuous family of bilinear forms whose
  Levi forms are positive definite on a compact set has a uniform lower bound `c ‖v‖²` there.
* `IsCompact.exists_pos_forall_sub_mul_sq_norm_le_re_leviForm`: for `f` with second derivative
  continuous on a compact set `K` and Levi form positive definite there, the Levi form has a
  uniform lower bound `c ‖v‖²` on `K`, which a perturbation lowers by at most half the change of
  the second derivative.
* `TauCeti.isOpen_setOf_forall_re_leviForm_toBilinForm_pos`: positive definiteness of the Levi
  form is an open condition on continuous bilinear forms.
* `TauCeti.exists_continuousOn_pos_forall_re_leviForm_pos`: strict Levi positivity is open in the
  fine `C²` topology, with a continuous positive tolerance function.
* `TauCeti.morseIndex_neg_eq_of_leviForm_eq_zero`,
  `TauCeti.morseIndex_eq_finrank_of_leviForm_eq_zero`: if the Levi form vanishes, then
  multiplication by `I` exchanges the positive and negative directions of the Hessian, so a
  nondegenerate Hessian has Morse index the complex dimension.

Here `∂f = (Df(x)(·) - I * Df(x)(I • ·)) / 2` is the complex-linear part of the real
differential. The statements use the complex-linear extension
`StrongDual.extendRCLike (Df(x)) = 2 ∂f`, which accounts for their factor `1/4`.

## References

* R. Hain, *Notes on the Morse theory of complex manifolds*.
* L. Hörmander, *An introduction to complex analysis in several variables*, Chapter II.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
-/

public section

open Complex ComplexConjugate Filter Metric Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {f g : V → ℝ} {x : V}

/-- The **Levi form** of a real function `f` at `x`: the sesquilinear form
`(D²f(x)(v, w) + D²f(x)(I • v, I • w) + I * (D²f(x)(I • v, w) - D²f(x)(v, I • w))) / 4`,
conjugate-linear in `v` and complex-linear in `w`. Its matrix entries in holomorphic coordinates
are the Wirtinger derivatives, with the arguments reversed: for `C²` `f` and coordinate vectors
`e_j`, `leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. -/
noncomputable def leviForm (f : V → ℝ) (x : V) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm

theorem leviForm_def (f : V → ℝ) (x : V) :
    leviForm f x = (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm :=
  (rfl)

/-- The real part of the Levi form. -/
@[simp]
theorem re_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).re =
      (fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ f) x (I • v) (I • w)) / 4 := by
  simp [leviForm_def]

/-- The imaginary part of the Levi form. -/
@[simp]
theorem im_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).im =
      (fderiv ℝ (fderiv ℝ f) x (I • v) w - fderiv ℝ (fderiv ℝ f) x v (I • w)) / 4 := by
  simp [leviForm_def]

/-- **The diagonal of the Levi form.** For a `C²` function, `leviForm f x v v` is the real number
`(Hess f(v, v) + Hess f(I • v, I • v)) / 4`. -/
theorem leviForm_apply_self (hf : ContDiffAt ℝ 2 f x) (v : V) :
    leviForm f x v v =
      ((hessianQuadraticForm f x v + hessianQuadraticForm f x (I • v)) / 4 : ℝ) := by
  have hB : (fderiv ℝ (fderiv ℝ f) x).toBilinForm.IsSymm := ⟨hf.isSymmSndFDerivAt (by simp)⟩
  rw [leviForm_def, LinearMap.BilinForm.leviForm_apply_self hB]
  simp

/-- At a local maximum of a real `C²` function, the Levi form is nonpositive on the diagonal. -/
theorem re_leviForm_nonpos_of_isLocalMax (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) (v : V) : (leviForm f x v v).re ≤ 0 := by
  rw [re_leviForm_apply]
  have hnear := hf.eventually_differentiableAt (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax v)
      (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax (Complex.I • v))) (by norm_num)

/-- The Levi form depends only on the germ of the function at the point. -/
theorem leviForm_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) : leviForm f x = leviForm g x := by
  rw [leviForm_def, leviForm_def, hfg.fderiv.fderiv_eq]

/-- **The sum rule.** -/
theorem leviForm_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    leviForm (f + g) x = leviForm f x + leviForm g x := by
  ext v w
  apply Complex.ext <;> simp [fderiv_fderiv_add hf hg] <;> ring

/-- Negating a function negates its Levi form. -/
@[simp]
theorem leviForm_neg (f : V → ℝ) (x : V) : leviForm (-f) x = -leviForm f x := by
  have hfd : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (-f)) x = -fderiv ℝ (fderiv ℝ f) x := by
    rw [hfd, fderiv_neg]
  ext v w
  apply Complex.ext <;> simp [h2] <;> ring

/-- The Levi form of a constant function vanishes. -/
@[simp]
theorem leviForm_const (c : ℝ) (x : V) : leviForm (fun _ : V ↦ c) x = 0 := by
  ext v w
  apply Complex.ext <;> simp

/-- The Levi form is real homogeneous in the function. -/
@[simp]
theorem leviForm_smul (a : ℝ) (f : V → ℝ) (x : V) :
    leviForm (a • f) x = (a : ℂ) • leviForm f x := by
  rw [leviForm_def, leviForm_def, fderiv_fderiv_const_smul, ← LinearMap.BilinForm.leviForm_smul]
  exact congrArg _ (map_smul ContinuousLinearMap.toLinearMap₁₂ a _)

/-- **The sum rule** for finite sums. -/
theorem leviForm_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    leviForm (∑ i ∈ s, f i) x = ∑ i ∈ s, leviForm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leviForm_smul 0 (0 : V → ℝ) x
  | insert i s hi ih =>
    have hs : ContDiffAt ℝ 2 (∑ j ∈ s, f j) x := by
      simpa only [Finset.sum_fn] using
        ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      leviForm_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Post-composition with a convex function.** If `φ'' ≥ 0` at `f x`, then the diagonal of the
Levi form of `φ ∘ f` dominates `φ'(f x)` times the diagonal of the Levi form of `f`. In particular,
if moreover `φ'(f x) > 0`, post-composition with `φ` preserves strict positivity of the Levi
form at `x`. -/
theorem le_re_leviForm_scalar_comp_apply_self {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) (hφ₂ : 0 ≤ iteratedDeriv 2 φ (f x)) (v : V) :
    deriv φ (f x) * (leviForm f x v v).re ≤ (leviForm (φ ∘ f) x v v).re := by
  simp only [re_leviForm_apply, fderiv_fderiv_scalar_comp_apply hφ hf, smul_eq_mul]
  nlinarith [mul_nonneg hφ₂ (add_nonneg (sq_nonneg (fderiv ℝ f x v))
    (sq_nonneg (fderiv ℝ f x (I • v))))]

/-- **Invariance under holomorphic maps.** If `g : W → V` is complex `C²` at `b` and `f` is real
`C²` at `g b`, then the Levi form of `f ∘ g` at `b` is the Levi form of `f` at `g b` evaluated on
the images under the complex derivative of `g`. The second derivative of `g` contributes to the
real Hessian of `f ∘ g` but not to its Levi form, because it is complex bilinear. -/
theorem leviForm_comp_apply {g : W → V} {b : W} (hf : ContDiffAt ℝ 2 f (g b))
    (hg : ContDiffAt ℂ 2 g b) (v w : W) :
    leviForm (f ∘ g) b v w = leviForm f (g b) (fderiv ℂ g b v) (fderiv ℂ g b w) := by
  have h1 (u : W) : fderiv ℝ g b u = fderiv ℂ g b u := by
    rw [(hg.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    rfl
  have h2 (u u' : W) : fderiv ℝ (fderiv ℝ g) b u u' = fderiv ℂ (fderiv ℂ g) b u u' :=
    hg.fderiv_fderiv_restrictScalars_apply u u'
  apply Complex.ext <;>
  simp [fderiv_fderiv_comp_apply hf (hg.restrict_scalars ℝ), h1, h2, smul_smul]
  ring

/-! ### The real part of a holomorphic function -/

/-- **The real part of a holomorphic function is pluriharmonic**: its Levi form vanishes. -/
@[simp]
theorem leviForm_re_eq_zero {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) :
    leviForm (fun z ↦ (g z).re) x = 0 := by
  rw [leviForm_def, LinearMap.BilinForm.leviForm_eq_zero_iff]
  intro v w
  simp [fderiv_fderiv_re_apply hg]

/-! ### Perturbations of the Levi form -/

/-- The diagonal of the real part of the Levi form, `(B, v) ↦ re (L_B(v, v))`, is jointly continuous
in the continuous real bilinear form `B` and the vector `v`. -/
theorem continuous_re_leviForm_toBilinForm_apply_self :
    Continuous fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V ↦ (z.1.toBilinForm.leviForm z.2 z.2).re := by
  simp only [LinearMap.BilinForm.re_leviForm_apply]
  have hvI : Continuous fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V ↦ I • z.2 :=
    continuous_const_smul I |>.comp continuous_snd
  exact ((continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd).add
    ((continuous_fst.clm_apply hvI).clm_apply hvI) |>.div_const 4

/-- **Uniform Levi positivity on compact sets.** Let `B` be a family of continuous real bilinear
forms on a finite-dimensional complex space, continuous on a compact set `K`. If the Levi form of
every `B x`, `x ∈ K`, is positive definite, then it is bounded below by `c ‖v‖²` for a single
`c > 0`. -/
theorem _root_.IsCompact.exists_pos_mul_sq_norm_le_re_leviForm [FiniteDimensional ℂ V]
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {B : X → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContinuousOn B K)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < ((B x).toBilinForm.leviForm v v).re) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ((B x).toBilinForm.leviForm v v).re := by
  have := FiniteDimensional.proper ℂ V
  set φ : X × V → ℝ := fun p ↦ ((B p.1).toBilinForm.leviForm p.2 p.2).re
  have hS : IsCompact (K ×ˢ sphere (0 : V) 1) := hK.prod (isCompact_sphere 0 1)
  have hφ : ContinuousOn φ (K ×ˢ sphere (0 : V) 1) := by
    have h₁ : ContinuousOn (fun p : X × V ↦ B p.1) (K ×ˢ sphere (0 : V) 1) :=
      hB.comp continuousOn_fst fun p hp ↦ hp.1
    exact continuous_re_leviForm_toBilinForm_apply_self.comp_continuousOn
      (h₁.prodMk continuousOn_snd)
  -- The Levi diagonal is homogeneous of degree two, so a bound on unit vectors suffices.
  have hhom (c : ℝ) (x : X) (h : ∀ u ∈ sphere (0 : V) 1, c ≤ φ (x, u)) (v : V) :
      c * ‖v‖ ^ 2 ≤ ((B x).toBilinForm.leviForm v v).re := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
    have hsmul : φ (x, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * ((B x).toBilinForm.leviForm v v).re := by
      simp only [φ]
      rw [LinearMap.BilinForm.re_leviForm_smul_smul, inv_pow]
    have := h _ hu
    rw [hsmul, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    linarith
  rcases (K ×ˢ sphere (0 : V) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx v ↦ hhom 1 x (fun u hu ↦ ?_) v⟩
    exact absurd (hempty.subset (mk_mem_prod hx hu)) (notMem_empty _)
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hφ
  exact ⟨φ p, hpos p.1 hp.1 p.2 (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩),
    fun x hx v ↦ hhom _ x (fun u hu ↦ hmin (mk_mem_prod hx hu)) v⟩

/-! ### Inertia of a Levi-flat function -/

end TauCeti
