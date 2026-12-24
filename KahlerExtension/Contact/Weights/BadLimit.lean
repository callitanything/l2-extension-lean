module

public import KahlerExtension.Foundations.Plane.GoodSet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Discarding the exceptional part of a fixed test

The sets where the Levi lower bound holds eventually contain
almost every point. For any individual compact test, make the
remaining squared norm smaller than any given tolerance.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {D S : Set E} {g : E → ℝ} {c : ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Suppose that at almost every point of `D` the Levi form of w_j is at least c |·|² for all
large j. For a compact set `S ⊆ D`, a continuous function g and δ > 0, there is an index j such
that the integral of g² over the points of `S` where this bound fails is at most δ. -/
theorem exists_good_index {w : ℕ → E → ℝ}
    (hw : ∀ j, ContDiff ℝ 2 (w j)) (hg : Continuous g) (hS : IsCompact S)
    (hs : S ⊆ D) (hl : ∀ᵐ z ∂μ.restrict D,
      ∀ᶠ j in atTop, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue (w j) z v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, (∫ z in S \ leviSuperlevel (w j) c, g z ^ 2 ∂μ) ≤ δ := by
  let G : E → ℝ := fun z => g z ^ 2
  let A : ℕ → Set E := fun j => (leviSuperlevel (w j) c)ᶜ
  have hG : Integrable G (μ.restrict S) :=
    ((hg.pow 2).continuousOn.integrableOn_compact hS)
  have hAm (j : ℕ) : MeasurableSet (A j) := (isClosed_leviSuperlevel (hw j) c).measurableSet.compl
  have hstrong (j : ℕ) : AEStronglyMeasurable ((A j).indicator G) (μ.restrict S) :=
    (hG.indicator (hAm j)).aestronglyMeasurable
  have hdom (j : ℕ) : ∀ᵐ z ∂μ.restrict S, ‖(A j).indicator G z‖ ≤ G z := by
    filter_upwards [] with z
    by_cases hz : z ∈ A j
    · simp [hz, G, Real.norm_eq_abs]
    · simp [hz, G, sq_nonneg]
  have hlim : ∀ᵐ z ∂μ.restrict S,
      Tendsto (fun j => (A j).indicator G z) atTop (𝓝 ((fun _ : E => (0 : ℝ)) z)) := by
    have hlS := ae_mono (Measure.restrict_mono hs le_rfl) hl
    filter_upwards [hlS] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with j hj
    have hgood : z ∈ leviSuperlevel (w j) c := hj
    simp [A, hgood]
  have hconv := tendsto_integral_of_dominated_convergence G hstrong hG hdom hlim
  have hconv' : Tendsto (fun j => ∫ z, (A j).indicator G z ∂μ.restrict S)
      atTop (𝓝 0) := by simpa using hconv
  have hevent : ∀ᶠ j in atTop, (∫ z, (A j).indicator G z ∂μ.restrict S) < δ :=
    hconv'.eventually (eventually_lt_nhds hδ)
  obtain ⟨j, hj⟩ := hevent.exists
  refine ⟨j, ?_⟩
  have heq : (∫ z, (A j).indicator G z ∂μ.restrict S) =
      ∫ z in S \ leviSuperlevel (w j) c, g z ^ 2 ∂μ := by
    rw [integral_indicator (hAm j), Measure.restrict_restrict (hAm j)]
    simp [A, G, Set.sdiff_eq, inter_comm]
  rw [← heq]
  exact hj.le

end KahlerExtension
