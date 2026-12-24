module

public import KahlerExtension.Foundations.Pseudoconvex.RegularSublevel

/-!
# Trapping a negative sublevel

Separate adjacent sublevels of an exhaustion and keep the closure
of a regular inner set strictly inside the domain in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E} {u v : E → ℝ}

/-- Let `u` be continuous on the open set `D` with compact sublevel sets in `D`. Let `v` be a
smooth function that is negative where `u ≤ c` and positive where `c + 1 ≤ u ≤ c + 2`, has
nonvanishing derivative at each of its zeros, and has positive definite Levi form where
`u ≤ c + 2`. Then there is a regular strict sublevel set `V` that contains `{u ≤ c}` and has
closure in `{u ≤ c + 1}`. -/
theorem regular_sublevel_between (hD : IsOpen D) (hu : ContinuousOn u D)
    (hc : ∀ t : ℝ, IsCompact {z ∈ D | u z ≤ t}) (c : ℝ)
    (hv : ContDiff ℝ ∞ v) (hl : ∀ z ∈ D, u z ≤ c → v z < 0)
    (hh : ∀ z ∈ D, c + 1 ≤ u z → u z ≤ c + 2 → 0 < v z)
    (hr : ∀ z, v z = 0 → fderiv ℝ v z ≠ 0)
    (hpos : ∀ z ∈ D, u z ≤ c + 2 → ∀ w : E, w ≠ 0 → 0 < leviValue v z w) :
    ∃ V : Set E, IsRegularStrictSublevel V ∧
      {z ∈ D | u z ≤ c} ⊆ V ∧ closure V ⊆ {z ∈ D | u z ≤ c + 1} := by
  let U : Set E := {z ∈ D | u z < c + 2}
  let V : Set E := {z ∈ U | v z < 0}
  let K : Set E := {z ∈ D | u z ≤ c + 1}
  have hU : IsOpen U := hu.isOpen_inter_preimage hD isOpen_Iio
  have hK : IsCompact K := hc (c + 1)
  have hVK : V ⊆ K := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    by_contra hn
    have hge : c + 1 ≤ u z := le_of_lt (lt_of_not_ge hn)
    have hpos' := hh z hz.1.1 hge (le_of_lt hz.1.2)
    linarith [hz.2]
  have hclK : closure V ⊆ K := closure_minimal hVK hK.isClosed
  have hclU : closure V ⊆ U := by
    intro z hz
    have hh := hclK hz
    exact ⟨hh.1, by linarith [hh.2]⟩
  refine ⟨V, ⟨hK.of_isClosed_subset isClosed_closure hclK, U, v, hU, hclU, hv, rfl, ?_, ?_⟩, ?_, hclK⟩
  · intro z hz w hw
    exact hpos z hz.1 (le_of_lt hz.2) w hw
  · intro z hz hzero
    exact hr z hzero
  · intro z hz
    exact ⟨⟨hz.1, by linarith [hz.2]⟩, hl z hz.1 hz.2⟩

end KahlerExtension
