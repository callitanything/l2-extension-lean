/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/StronglyMeasurable/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Strong measurability and finite-support approximation

A continuous function from a space with the Borel `σ`-algebra to a pseudo-metrizable space is
strongly measurable as soon as its range lies in a compact set, or its domain is σ-compact, since
the range is then separable. No countability assumption on the domain is needed.

Strong measurability also descends along a surjective local homeomorphism out of a Lindelöf
space: a function on its codomain is strongly measurable exactly when its composite with the local
homeomorphism is. Extending an `mΩ`-strongly measurable function by zero outside a set `T` gives
an `mProd`-strongly measurable function on `ι × Ω` whenever `T ×ˢ A` is `mProd`-measurable for all
`mΩ`-measurable `A`.

Finite-support approximation transfers between strongly measurable functions whenever
convergence of the constant zero sequence to the first implies convergence to the second. A
function that is strongly measurable for a σ-algebra with finitely many sets has finite range.

## Main results

* `Continuous.stronglyMeasurable_of_range_subset_isCompact`: a continuous function whose range
  lies in a compact set is strongly measurable.
* `Continuous.stronglyMeasurable_of_sigmaCompactSpace`: a continuous function out of a σ-compact
  space is strongly measurable.
* `IsLocalHomeomorph.stronglyMeasurable_comp_iff`: `g ∘ f` is strongly measurable exactly when
  `g` is, for a surjective local homeomorphism `f` out of a Lindelöf space.
* `MeasureTheory.StronglyMeasurable.indicator_prod`: extending an `mΩ`-strongly measurable
  function by zero outside a set `T` preserves strong measurability on `ι × Ω` when measurable
  rectangles `T ×ˢ A` are `mProd`-measurable.
* `MeasureTheory.FinStronglyMeasurable.of_tendsto_const_zero`: transfer finite-support
  approximation using convergence of constant zero sequences.
* `MeasureTheory.StronglyMeasurable.finite_range_of_finite_measurableSet`: a function that is
  strongly measurable for a finite σ-algebra has finite range.
-/

public section

open MeasureTheory TopologicalSpace

open scoped Topology

/-- A continuous function whose range lies in a compact set is strongly measurable, without any
countability assumption on the domain. -/
theorem Continuous.stronglyMeasurable_of_range_subset_isCompact {X Z : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {u : X → Z} (hu : Continuous u) {s : Set Z} (hs : IsCompact s)
    (hus : ∀ x, u x ∈ s) : StronglyMeasurable u := by
  borelize Z
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨hu.measurable, ?_⟩
  exact (hs.isSeparable).mono (Set.range_subset_iff.2 hus)

namespace MeasureTheory

open Filter Set

end MeasureTheory

end
