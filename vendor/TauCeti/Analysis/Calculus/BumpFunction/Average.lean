/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/BumpFunction/Average.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

import TauCeti.Analysis.Calculus.BumpFunction.Normed

/-!
# Normalized bump averages

This file defines averaging against a normalized smooth bump for a strongly continuous family of
`𝕜`-linear isometries of a normed space, indexed by a finite-dimensional real normed space. The
resulting `𝕜`-linear operator is a contraction, commutes with continuous linear maps that intertwine
the isometry families, and converges strongly to the value of the family at zero as the bump radius
shrinks to zero. The family may be given in any type of bundled linear isometries, such as linear
isometry equivalences.

## Main declarations

* `TauCeti.normedBumpAverageL`: normalized-bump averaging for a strongly continuous family of
  linear isometries on a normed space.
* `TauCeti.normedBumpAverageL_comm`: an intertwining continuous linear map commutes with
  normalized-bump averaging.
* `TauCeti.norm_normedBumpAverageL_le_one`: normalized-bump averaging is a contraction.
* `TauCeti.tendsto_normedBumpAverageL`: normalized-bump averages converge strongly as their radii
  shrink to zero.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1; H. Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 4.21.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory
open scoped Convolution

variable {𝕜 E F 𝓕 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [FunLike 𝓕 F F] [LinearIsometryClass 𝓕 𝕜 F F]

private theorem integrable_normed_smul_neg (phi : ContDiffBump (0 : E)) (mu : Measure E)
    [IsLocallyFiniteMeasure mu] [mu.IsOpenPosMeasure]
    (T : E → 𝓕) (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    Integrable (fun t ↦ phi.normed mu t • T (-t) f) mu :=
  phi.integrable_normed_smul mu ((hT f).comp continuous_neg)

/-- Averaging a strongly continuous family of linear isometries against the normalized form of a
smooth bump centred at zero, as a continuous linear operator. The continuity hypothesis makes the
compactly supported integrand Bochner integrable. As with `MeasureTheory.average`, completeness is
needed only for the integral to have its usual value, and is therefore assumed by the convergence
theorem rather than this definition. -/
def normedBumpAverageL (phi : ContDiffBump (0 : E)) (mu : Measure E)
    [IsLocallyFiniteMeasure mu] [mu.IsOpenPosMeasure] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) : F →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun f := ∫ t, phi.normed mu t • T (-t) f ∂mu
      map_add' f g := by
        simp only [map_add, smul_add]
        exact integral_add (integrable_normed_smul_neg phi mu T hT f)
          (integrable_normed_smul_neg phi mu T hT g)
      map_smul' c f := by simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] } 1
    fun f ↦ calc
      ‖∫ t, phi.normed mu t • T (-t) f ∂mu‖ ≤ ∫ t, phi.normed mu t * ‖f‖ ∂mu :=
        norm_integral_le_of_norm_le (phi.integrable_normed.mul_const _) <| .of_forall fun t ↦ by
          rw [norm_smul, Real.norm_of_nonneg (phi.nonneg_normed t), norm_map]
      _ = 1 * ‖f‖ := by rw [integral_mul_const, phi.integral_normed]

/-- The defining Bochner-integral formula for `normedBumpAverageL`. -/
theorem normedBumpAverageL_apply (phi : ContDiffBump (0 : E))
    (mu : Measure E) [IsLocallyFiniteMeasure mu] [mu.IsOpenPosMeasure] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    normedBumpAverageL phi mu T hT f = ∫ t, phi.normed mu t • T (-t) f ∂mu := by
  rfl

/-- Normalized-bump averages of a strongly continuous family of linear isometries converge to
the value of the family at zero as the bump radii tend to zero. -/
theorem tendsto_normedBumpAverageL [CompleteSpace F] {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0))
    (mu : Measure E) [mu.IsAddHaarMeasure] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    Tendsto (fun i ↦ normedBumpAverageL (phi i) mu T hT f) l (nhds (T 0 f)) := by
  simpa only [normedBumpAverageL_apply, convolution_lsmul, zero_sub] using
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := mu) hphi (hT f) (0 : E)

end TauCeti
