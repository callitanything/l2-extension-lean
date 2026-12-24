/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Analytic/ContinuousMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Topology.ContinuousMap.Interval

/-!
# Analytic families in the uniform norm

Joint analyticity near a parameter times a compact set gives analyticity of the family with
values in the continuous functions on that compact set. Thus it supplies a single convergent
parameter power series whose coefficients are continuous boundary functions, with convergence
uniform in the boundary variable. This is the input needed for coefficientwise contour
integration of parameter expansions.
Conversely, restricting a native power series to a compact family of points bounded strictly
inside its ball of representation gives a series converging in the uniform norm. This permits
continuous linear operations on the boundary values to pass through the native series.

The compact set is presented by a continuous map from any compact space to a complex normed
space. In particular it may be a circle or a product of circles of different radii. Only the
parameter space must be finite dimensional. No global regularity is required: `ContinuousMap.mkD`
provides a representative away from the neighbourhood where the boundary functions are continuous.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-- Restricting a native power series to a compact family of points strictly inside its ball
of representation gives a series converging in the uniform norm. In particular, its terms may
be passed through any continuous linear operation on continuous functions. -/
theorem HasFPowerSeriesOnBall.hasSum_compact
    {𝕜 E F K : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [TopologicalSpace K] [CompactSpace K]
    {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {a : E} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p a r) (g : C(K, E)) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < r) (hg : ∀ z, ‖g z - a‖ ≤ s) :
    HasSum (fun n ↦ (⟨fun z ↦ p n (fun _ ↦ g z - a), by fun_prop⟩ : C(K, F)))
      ⟨fun z ↦ f (g z), hf.continuousOn.comp_continuous g.continuous fun z ↦ by
        rw [Metric.mem_eball, eDist_eq_eNorm_sub]
        exact lt_of_le_of_lt (by exact_mod_cast hg z) hs⟩ := by
  let q : ℕ → C(K, F) := fun n ↦ ⟨fun z ↦ p n (fun _ ↦ g z - a), by fun_prop⟩
  have hq : Summable q := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (p.summable_norm_mul_pow (hs.trans_le hf.r_le))
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro z
    exact ((p n).le_opNorm _).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact hg z)
  have heval (z : K) : (∑' n, q n) z = f (g z) := by
    apply (hq.hasSum.mapL (ContinuousMap.evalCLM 𝕜 z)).unique
    exact hf.hasSum_sub (by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub]
      exact lt_of_le_of_lt (by exact_mod_cast hg z) hs)
  convert hq.hasSum using 1
  exact (ContinuousMap.ext heval).symm

namespace TauCeti

variable {E W F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace K] [CompactSpace K] {i : K → W} {f : E × W → F} {a : E}

end TauCeti
