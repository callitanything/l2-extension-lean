module

public import KahlerExtension.Cutoffs.DirichletIntegral.DualCross

/-!
# Uniform direction estimates for smooth bounded contractions

Fix the constant before choosing the saturation index, then use
the cutoff sequence for that individual bounded function.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {u : E → ℝ} {v : E} {χ : ℕ → E → ℝ}

/-- Let N be open and bounded with an energy cutoff sequence for D, and let u ≥ 0 be measurable
with dual bounds on N ∩ D in all directions. Then for each direction v there is one constant
C ≥ 0 such that all saturations of u satisfy the directional bound on the whole of N. -/
theorem bounded_contractions (hN : IsOpen N) (hb : Bornology.IsBounded N)
    (hχ : IsEnergyCutoffSequence D N χ)
    (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z) (hd : ∀ v, HasDualBound (N ∩ D) u v) :
    ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, DirectionalBound N (saturation n ∘ u) v C := by
  intro v
  obtain ⟨C, hC, hbound⟩ := (hd v).saturations
  refine ⟨C, hC, ?_⟩
  intro n
  apply (hbound n).cross hN hb hχ
  · exact (saturation_smooth n).continuous.measurable.comp hum
  · intro z
    have hz := saturation_bounds n (hu0 z)
    rw [Function.comp_apply, abs_of_nonneg hz.1]
    exact hz.2.2

/-- Every saturation of a nonnegative measurable function is locally integrable on E. -/
theorem sat_locallyIntegrable (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z) (n : ℕ) :
    LocallyIntegrable (saturation n ∘ u) (complexVolume E) := by
  have hm : Measurable (saturation n ∘ u) := (saturation_smooth n).continuous.measurable.comp hum
  apply (locallyIntegrable_const ((n : ℝ) + 1)).mono hm.aestronglyMeasurable
  filter_upwards with z
  have hz := saturation_bounds n (hu0 z)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hz.1, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  exact hz.2.2

end KahlerExtension
