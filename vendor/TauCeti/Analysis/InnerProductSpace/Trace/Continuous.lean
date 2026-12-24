/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Trace/Continuous.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The metric trace of continuous bilinear maps

On a finite-dimensional real inner product space `E`, the metric trace
`LinearMap.BilinMap.metricTrace` of a continuous bilinear map `H : E →L E →L F` is bounded by
`dim E * ‖H‖`, so it is a continuous linear map `TauCeti.traceL` on the space of continuous
bilinear maps. In an orthonormal basis `eᵢ` it is `H ↦ ∑ᵢ H eᵢ eᵢ`. The Laplacian is the trace of
the second Fréchet derivative (`TauCeti.laplacian_eq_traceL`).

## Main declarations

* `TauCeti.traceL`: the trace `H ↦ ∑ᵢ H eᵢ eᵢ` of a continuous bilinear map, as a continuous
  linear map.
* `ContinuousLinearMap.traceL_apply_eq_metricTrace`: it is the metric trace
  `LinearMap.BilinMap.metricTrace` of the underlying bilinear map.
* `ContinuousLinearMap.traceL_apply`, `ContinuousLinearMap.traceL_apply_eq_sum`: in the standard
  orthonormal basis, or in any orthonormal basis, it is the sum of the diagonal values.
* `ContinuousLinearMap.norm_traceL_apply_le`: `‖traceL H‖ ≤ dim E * ‖H‖`.
* `ContinuousLinearMap.traceL_flip`, `ContinuousLinearMap.traceL_bilinearComp_linearIsometryEquiv`,
  `TauCeti.traceL_innerSL`: the trace is invariant under transposition and pullback along a linear
  isometric equivalence, and the trace of the inner product is the dimension.
* `ContinuousLinearMap.traceL_smulRight`: the trace of the rank-one map `f.smulRight A` is `A`
  evaluated at the Riesz representative of `f`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The metric trace of a continuous bilinear map is bounded by the dimension times its norm. This
is the bound making `TauCeti.traceL` continuous; use `ContinuousLinearMap.norm_traceL_apply_le`. -/
private theorem norm_metricTrace_toLinearMap₁₂_le (H : E →L[ℝ] E →L[ℝ] F) :
    ‖LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ H)‖ ≤
      Module.finrank ℝ E * ‖H‖ := by
  have h := H.norm_sum_apply_apply_le Finset.univ
    (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ E)
  rw [mul_comm] at h
  simpa [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ E)] using h

/-- The metric trace `H ↦ ∑ᵢ H eᵢ eᵢ` of a continuous bilinear map, as a continuous linear map:
`LinearMap.BilinMap.metricTrace` of the underlying bilinear map, which is bounded by the dimension
of `E` times the norm of `H`. The Laplacian is the trace of the second Fréchet derivative
(`TauCeti.laplacian_eq_traceL`). -/
noncomputable def traceL : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
  (LinearMap.BilinMap.metricTrace ∘ₗ ContinuousLinearMap.toLinearMap₁₂).mkContinuous
    (Module.finrank ℝ E) fun H : E →L[ℝ] E →L[ℝ] F ↦ norm_metricTrace_toLinearMap₁₂_le H

/-- The continuous trace of a bilinear map is the metric trace of the underlying bilinear map. -/
theorem _root_.ContinuousLinearMap.traceL_apply_eq_metricTrace (H : E →L[ℝ] E →L[ℝ] F) :
    traceL H = LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ H) := by
  rw [traceL, LinearMap.mkContinuous_apply, LinearMap.comp_apply]

/-- In any orthonormal basis `b`, the trace of a bilinear map is the sum of its diagonal values
`∑ᵢ H bᵢ bᵢ`. -/
theorem _root_.ContinuousLinearMap.traceL_apply_eq_sum {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    traceL H = ∑ i, H (b i) (b i) := by
  rw [H.traceL_apply_eq_metricTrace, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- The trace of a bilinear map is the sum of its diagonal values on the standard orthonormal
basis. -/
theorem _root_.ContinuousLinearMap.traceL_apply (H : E →L[ℝ] E →L[ℝ] F) :
    traceL H = ∑ i, H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) :=
  H.traceL_apply_eq_sum (stdOrthonormalBasis ℝ E)

/-- The trace of the real inner product is the dimension of the space. -/
@[simp] theorem traceL_innerSL :
    traceL (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) = (Module.finrank ℝ E : ℝ) := by
  rw [ContinuousLinearMap.traceL_apply_eq_metricTrace, ContinuousLinearMap.toLinearMap₁₂_innerSL,
    ← innerₗ, LinearMap.BilinMap.metricTrace_inner]

end TauCeti
