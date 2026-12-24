module

public import KahlerExtension.Extension.CompleteExtension
public import KahlerExtension.OhsawaTakegoshi.UnitReduction
public import KahlerExtension.OhsawaTakegoshi.RegularSolver

/-!
# Reduction to one smooth estimate on domains of unit diameter

Theorem 1.1 follows from an extension estimate on pseudoconvex sets, which
is a hypothesis in this file. The first theorem needs this estimate only for
hyperplane sections of regular strictly pseudoconvex sets of diameter at most
one, smooth weights, and data defined near the closed hyperplane section, with
a constant that does not depend on the dimension. The second theorem takes the
normal solution estimate as its only analytic input.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

universe u

variable {E S : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
  {D : Set E} {A : E → E →L[ℂ] E} {φ : E → EReal} {k : ℕ}

/-- Theorem 1.1 from one constant `C ≥ 1` for the regular hyperplane problem at diameter at
most one, valid in all dimensions. The constant in codimension `k` is
(max(1, diam D)² · C)^k. -/
theorem IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_regularHyperplane
    (h : IsBoundedCompleteKahlerDomain D A) {C : ℝ≥0}
    (hC : 1 ≤ C) (hreg : HasRegularHyperplaneExtension.{u} 1 C)
    (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (hφ : IsPSHOn φ D) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L)
      φ (((max 1 (diam D).toNNReal) ^ 2 * C) ^ k) := by
  by_cases hk0 : k = 0
  · subst k
    rw [pow_zero]
    exact hasExtensionEstimate_codim_zero a L (by simpa using hk) D φ
  exact h.hasExtensionEstimate_of_bound (IsOhsawaTakegoshiBound.of_regularHyperplane hC hreg)
    (Nat.pos_of_ne_zero hk0) hk a L hφ

/-- Theorem 1.1 with constant (max(1, diam D)² · 16π)^k, assuming only the
normal solution estimate on regular strict sublevels. No vendored result is used. -/
theorem IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_normalSolver
    (h : IsBoundedCompleteKahlerDomain D A)
    (hsolve : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E], HasNormalSolver.{u} E)
    (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (hφ : IsPSHOn φ D) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L)
      φ (((max 1 (diam D).toNNReal) ^ 2 * regularHyperplaneConstant) ^ k) :=
  h.hasExtensionEstimate_of_regularHyperplane one_le_regularHyperplaneConstant
    (hasRegularHyperplaneExtension_of_normalSolver hsolve) hk a L hφ

end KahlerExtension
