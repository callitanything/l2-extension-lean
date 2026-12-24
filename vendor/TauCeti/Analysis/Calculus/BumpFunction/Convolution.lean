/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Analysis/Calculus/BumpFunction/Convolution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero approximates uniformly
continuous Banach-valued functions uniformly. On a set `s`, uniform continuity on a fixed
thickening of `s` suffices, with no measurability assumption elsewhere. On a compact set,
continuity on a neighbourhood suffices
(`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`).
For uniformly continuous functions, this upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
For translation-invariant measures, mollifying a locally integrable function gives a smooth one
(`ContDiffBump.contDiff_normed_convolution`).
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`), almost-everywhere membership in a closed convex set
(`ContDiffBump.normed_convolution_mem_of_convex`), and its Lipschitz constant, since it averages
the differences of translates (`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function whenever open sets are measurable, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function, and averages
`∫ ρ_i (c - t) • g t dt` of an almost-everywhere strongly measurable function `g` tend to `g c`
at every point `c` of continuity (`ContDiffBump.tendsto_integral_normed_sub_smul`). Integrating
a function `H` on a product `X × G` against normalized bumps in the second variable tends to the
integral of `H (·, 0)` when `H` is continuous on `X × ball 0 δ` for some `δ > 0` and, on that
tube, vanishes outside `K × G` for a compact set `K` of finite measure
(`ContDiffBump.tendsto_integral_prod_normed_smul`).

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_smul`).
For a compactly supported function, the entire sequence of convolutions can be supported in
one compact subset of any prescribed neighbourhood of its support
(`HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset`).
Mollifying a continuous function `h` with `‖h‖ ≤ M` along these bumps approximates it in `L¹` of
any finite measure by smooth functions with `‖ψ‖ ≤ M`, supported in a given closed thickening of
the support of `h` (`Continuous.exists_contDiff_norm_le_lintegral_sub_le`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The inner radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rIn_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rIn = R / (2 * (n + 1)) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The outer radius of `ContDiffBump.shrinking` is twice its inner radius. -/
theorem rOut_shrinking_eq_two_mul_rIn (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = 2 * (shrinking hR n : ContDiffBump c).rIn := by
  simp only [rOut_shrinking, rIn_shrinking]
  field_simp

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Shrinking

section Local

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F]

end Local

section FiniteDim

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

/-- The support of a normalized-bump convolution lies in the closed radius-neighborhood
of the support of the other factor, expressed as a Minkowski sum. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : G)) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ closedBall 0 ρ.rOut + tsupport g := by
  apply closure_minimal
  · exact (support_convolution_subset _).trans
      (Set.add_subset_add ((ρ.support_normed_subset μ).trans ball_subset_closedBall) subset_closure)
  · exact (isClosed_tsupport g).add_left_of_isCompact (isCompact_closedBall _ _)

variable [BorelSpace G]

variable [μ.IsAddHaarMeasure]

variable [CompleteSpace F]

end FiniteDim

end ContDiffBump
