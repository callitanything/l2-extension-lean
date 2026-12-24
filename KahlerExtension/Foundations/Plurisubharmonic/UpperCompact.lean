module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH

/-!
# Local upper bounds over compact subsets

The upper bound used to normalize pole functions in Lemma 6.1 can
be chosen on any fixed compact subset of the domain, even when
the function takes the value minus infinity.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {ψ : E → EReal}

/-- A plurisubharmonic function on `U` has a positive real upper bound on each compact subset of
`U`. -/
theorem IsPSHOn.compact_bound (h : IsPSHOn ψ U) {S : Set E}
    (hS : IsCompact S) (hs : S ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ S, ψ z ≤ (M : EReal) := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, hmax⟩ := (h.1.mono hs).exists_isMaxOn hne hS
    obtain ⟨m, hm, _⟩ := EReal.exists_between_coe_real (h.2.1 a (hs ha))
    refine ⟨max m 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
    intro z hz
    have hma : ψ a ≤ (m : EReal) := hm.le
    have hmm : (m : EReal) ≤ ((max m 1 : ℝ) : EReal) := by exact_mod_cast le_max_left m 1
    exact (hmax hz).trans (hma.trans hmm)
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, by norm_num, ?_⟩
    simp [hSempty]

end KahlerExtension
