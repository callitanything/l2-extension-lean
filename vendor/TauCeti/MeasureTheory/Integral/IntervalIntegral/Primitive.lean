/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/IntervalIntegral/Primitive.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Primitives of integrable functions on the line

Facts about the primitive `t ↦ ∫ s in t₀..t, f s` of a vector-valued function `f`, which are
used to identify weak derivatives on an interval with ordinary primitives.

* `TauCeti.intervalIntegral.exists_continuous_primitive_Icc`: a continuous integrand on a closed
  interval has a globally continuous primitive with the prescribed derivative there and the
  expected increments between points of the interval.
* `TauCeti.intervalIntegral.continuousOn_primitive_interval_of_locallyIntegrableOn`: if `f` is
  only locally integrable on an open interval, its primitive based at a point of the interval is
  continuous on the interval.
  Mathlib's `intervalIntegral.continuousOn_primitive_interval'` covers a compact interval on which
  `f` is integrable.
* `TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo`: if `f` is
  integrable on the open interval `(a, b)`, its primitive based at a point of `[a, b]` is
  continuous on the closed interval `[a, b]`.
* `TauCeti.intervalIntegral.continuousOn_setIntegral_Ioo_add`: for a measure without atoms and
  `g` integrable on `(s, t)`, the window integral `a ↦ ∫ u in Ioo a (a + α), g u ∂μ` is
  continuous on `[s, t - α]`.
* `TauCeti.intervalIntegral.setIntegral_Ioo_add_adjacent_intervals`: for a measure without atoms,
  a set integral over `(a, c)` splits at any `b ∈ [a, c]` into the integrals over `(a, b)` and
  `(b, c)`.
* `TauCeti.intervalIntegral.tendsto_integral_excise`: excising a symmetric interval around an
  interior point `c ∈ uIoo a b` from an interval-integrable function recovers the full interval
  integral as `ε → 0`.
* `TauCeti.intervalIntegral.continuousOn_integral_prod`: the interval integral
  `(s, t) ↦ ∫ x in s..t, f x ∂μ` is jointly continuous in both endpoints on
  `uIcc a b ×ˢ uIcc a b` whenever `f` is interval integrable on `a..b` and `μ` has no atoms.
* `TauCeti.intervalIntegral.tendsto_sum_integral_Ico_add_sub`: for `a ≤ n` and `f` interval
  integrable on `a..n`, summing `∫ x in (j + δ₁ i)..(j + 1 - δ₂ i), f x ∂μ` over `j ∈ [a, n)`
  converges to `∫ x in a..n, f x ∂μ` as `δ₁, δ₂ → 0` from the right.
* `TauCeti.intervalIntegral.lipschitzWith_primitive`: the primitive of a locally integrable
  function bounded almost everywhere by `K` is `K`-Lipschitz.
* `TauCeti.intervalIntegral.integrableOn_primitive_of_integrableOn_Ioo` and
  `TauCeti.intervalIntegral.integral_norm_primitive_le`: such a primitive is integrable on
  `(a, b)`, with `L¹(a, b)` norm at most `(b - a) ‖f‖₁`.
* `MeasureTheory.IntegrableOn.continuousOn_intervalIntegral_left`: if `f` is integrable on
  `[a, b]`, the primitive `s ↦ ∫ r in s..b, f r` with variable lower limit is continuous on
  `[a, b]`; this is the `Icc` form of Mathlib's
  `intervalIntegral.continuousOn_primitive_interval_left`.
* `Continuous.contDiff_one_primitive`: the primitive of a continuous function is `C¹`.
* `TauCeti.intervalIntegral.memLp_primitive`: on a bounded interval `(a, b)`, the primitive based
  at a point of `[a, b]` of a function integrable on `(a, b)` lies in every `Lᵖ(a, b)`, for any
  measure finite on compact sets.
* `TauCeti.intervalIntegral.eLpNorm_primitive_le` and
  `TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm`: on a bounded interval `(a, b)`,
  the primitive based at a point of `[a, b]` is bounded by the `L¹(a, b)` norm of `f`, so its
  `Lᵖ(a, b)` norm is at most `(b - a) ^ (1 / p) ‖f‖₁`, and hence at most `(b - a) ‖f‖_p`.
* `TauCeti.intervalIntegral.continuous_of_forall_eq_add_integral`,
  `TauCeti.intervalIntegral.norm_le_of_forall_eq_add_integral` and
  `TauCeti.intervalIntegral.isCompact_closure_range_of_forall_eq_add_integral`: a family of
  primitives `c + ∫_{t₀}^· d v` in `C([a, b], E)` is continuous in `v` when `d v` is continuous in
  `v` in `L¹(a, b)`, is bounded by `‖c‖ + ∫ B` when `‖d v‖ ≤ B`, and then has relatively compact
  range (Arzelà–Ascoli).
* `ContDiff.contDiff_add_one_integral`: the primitive of a `C^k` function on `ℝ` is `C^(k+1)`.
* `Continuous.exists_hasDerivAt_of_integral_eq_zero` and
  `ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero`: a mean-zero function with support
  inside an open interval has a primitive supported inside the same interval.
* `ContDiff.exists_contDiff_deriv_eq_sub_integral_mul`: subtracting the integral times an
  integral-one test gives a primitive supported inside the common open interval.
* `TauCeti.intervalIntegral.integral_eq_of_ae_eq_Icc`: a.e. equal velocities on a closed interval
  give equal integrals from its left endpoint.
* `TauCeti.intervalIntegral.continuousOn_of_forall_eq_add_integral`: a path given by a constant
  plus the integral primitive of an interval-integrable velocity is continuous on the interval.
* `TauCeti.intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral`: an integral path has its
  specified velocity as its derivative almost everywhere on the closed interval.
* `TauCeti.intervalIntegral.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral`: a
  continuous velocity gives an everywhere within derivative and C¹ regularity of the integral path.
* `TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le`: integration by parts
  between a `C¹` scalar function `φ : ℝ → 𝕜` (`[RCLike 𝕜]`) and the primitive of an integrable `f`,
  which need not be differentiable anywhere:
  `∫ t in a..b, φ' t • ∫ s in a..t, f s = φ b • ∫ s in a..b, f s - ∫ t in a..b, φ t • f t`.
  It is proved by exchanging the order of integration (Fubini's theorem), so no differentiation of
  the primitive is needed.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace TauCeti

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-! ### Families of primitives -/

section Family

variable {X : Type*} {μ : Measure ℝ} [NullSingletonClass μ] {t₀ : ℝ} {c : E}

end Family

variable [CompleteSpace E]

end intervalIntegral

end TauCeti

/-- A continuous function supported inside `Ioo a b` with integral zero has a primitive
whose support is also inside `Ioo a b`. -/
theorem Continuous.exists_hasDerivAt_of_integral_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {φ : ℝ → F} (hφc : Continuous φ) (hφs : tsupport φ ⊆ Ioo a b)
    (hint : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → F, (∀ t, HasDerivAt ψ (φ t) t) ∧ tsupport ψ ⊆ Ioo a b := by
  have hφ0 : ∀ x, x ∉ Ioo a b → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
  rcases le_or_gt b a with hba | hab
  · have hφ0' : φ = 0 := funext fun x ↦ hφ0 x (by simp [Ioo_eq_empty (not_lt.mpr hba)])
    exact ⟨0, fun _ ↦ by simp [hφ0'], by simp⟩
  set ψ : ℝ → F := fun t ↦ ∫ s in a..t, φ s
  have hderiv (t : ℝ) : HasDerivAt ψ (φ t) t :=
    (hφc.integral_hasStrictDerivAt a t).hasDerivAt
  obtain ⟨εa, hεa, hφa⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).1.ne rfl)
  obtain ⟨εb, hεb, hφb⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).2.ne rfl)
  have hleft (t : ℝ) (ht : t < a + εa) : ψ t = 0 :=
    TauCeti.integral_eq_zero_of_lt_add (fun x hx ↦ hφ0 x fun h ↦ h.1.not_ge hx) hφa ht
  have hright (t : ℝ) (ht : b - εb < t) : ψ t = 0 := by
    have hab0 : ∫ s in a..b, φ s = 0 := by
      rw [intervalIntegral.integral_of_le hab.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
          hφ0 s fun h ↦ hs (mem_Ioc.mpr ⟨h.1, h.2.le⟩), hint]
    have htb : ∫ s in t..b, φ s = 0 := by
      rw [← neg_neg t, ← neg_neg b, ← intervalIntegral.integral_comp_neg]
      exact TauCeti.integral_eq_zero_of_lt_add
        (fun x hx ↦ hφ0 _ fun h ↦ h.2.not_ge (le_neg.mp hx))
        (fun y hy ↦ hφb (by rwa [← dist_neg_neg, neg_neg])) (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφc.intervalIntegrable (μ := volume) a t) (hφc.intervalIntegrable t b)
    rwa [htb, add_zero, hab0] at hadd
  have hsupp : tsupport ψ ⊆ Icc (a + εa) (b - εb) := closure_minimal
    (fun t ht ↦ ⟨not_lt.mp fun h ↦ ht (hleft t h), not_lt.mp fun h ↦ ht (hright t h)⟩) isClosed_Icc
  exact ⟨ψ, hderiv, hsupp.trans (Icc_subset_Ioo (lt_add_of_pos_right a hεa) (sub_lt_self b hεb))⟩

/-- A mean-zero `C^n` function supported inside an open interval has a `C^(n + 1)` primitive
supported inside that interval. This includes continuous and smooth functions. -/
theorem ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {n : ℕ∞} {φ : ℝ → F} (hφ : ContDiff ℝ n φ)
    (hφs : tsupport φ ⊆ Ioo a b) (hint : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → F, ContDiff ℝ ((n : ℕ∞ω) + 1) ψ ∧ tsupport ψ ⊆ Ioo a b ∧ deriv ψ = φ := by
  obtain ⟨ψ, hψ, hs⟩ := hφ.continuous.exists_hasDerivAt_of_integral_eq_zero hφs hint
  have hd : deriv ψ = φ := funext fun t ↦ (hψ t).deriv
  refine ⟨ψ, contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hψ t).differentiableAt, ?_, hd ▸ hφ⟩, hs, hd⟩
  exact fun h ↦ (WithTop.coe_ne_top h).elim

/-- Subtracting the integral times an integral-one function gives a supported primitive
whose derivative is the resulting mean-zero function. -/
theorem ContDiff.exists_contDiff_deriv_eq_sub_integral_mul
    {a b : ℝ} {n : ℕ∞} {g ρ : ℝ → ℝ} (hg : ContDiff ℝ n g) (hgS : tsupport g ⊆ Ioo a b)
    (hρ : ContDiff ℝ n ρ) (hρS : tsupport ρ ⊆ Ioo a b) (hρint : ∫ x, ρ x = 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((n : ℕ∞ω) + 1) ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      deriv ψ = fun x ↦ g x - (∫ y, g y) * ρ x := by
  have compact {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo a b) : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hf.trans Ioo_subset_Icc_self)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport (compact hgS)
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport (compact hρS)
  refine (hg.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero ?_ ?_
  · exact (tsupport_sub _ _).trans (union_subset hgS (tsupport_mul_subset_right.trans hρS))
  · rw [integral_sub hgi (hρi.const_mul _), integral_const_mul, hρint, mul_one, sub_self]
