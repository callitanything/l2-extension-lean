module

public import KahlerExtension.Foundations.Pseudoconvex.RegularSublevel
public import KahlerExtension.Foundations.Pseudoconvex.ReciprocalPSH
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH
public import KahlerExtension.Foundations.Pseudoconvex.Basic

/-!
# A barrier on each regular sublevel

For the converse direction in the regular reduction of Lemma 2.3,
a negative reciprocal of the defining function exhausts each set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E}

/-- A regular strict sublevel set is pseudoconvex. -/
theorem IsRegularStrictSublevel.isPseudoconvex (h : IsRegularStrictSublevel D) :
    IsPseudoconvex D := by
  obtain ⟨hcompact, U, u, hU, hDU, hu, hD, hlev, _⟩ := h
  have hopen : IsOpen D := by rw [hD]; exact hU.inter (isOpen_lt hu.continuous continuous_const)
  have hneg : ∀ z ∈ D, u z < 0 := by
    intro z hz
    rw [hD] at hz
    exact hz.2
  have hpsh : IsPSHOn (fun z => (u z : EReal)) D := by
    apply isPSHOn_of_levi (hu.of_le (by norm_num))
    intro z hz v
    by_cases hv : v = 0
    · subst v
      simp [leviValue, secondReal]
    · exact (hlev z (hDU (subset_closure hz)) v hv).le
  refine ⟨hopen, (fun z => -1 / u z), ?_, isPSHOn_neg_reciprocal hu.continuous.continuousOn hpsh hneg, ?_⟩
  · exact continuousOn_const.div hu.continuous.continuousOn (fun z hz => ne_of_lt (hneg z hz))
  · intro c
    by_cases hc : 0 < c
    · have heq : {z ∈ D | -1 / u z ≤ c} = closure D ∩ {z | u z ≤ -1 / c} := by
        ext z
        constructor
        · rintro ⟨hz, hzle⟩
          refine ⟨subset_closure hz, ?_⟩
          have hi := (div_le_iff_of_neg (hneg z hz)).mp hzle
          apply (le_div_iff₀ hc).mpr
          nlinarith
        · rintro ⟨hz, hzle⟩
          have hzn : u z < 0 := by
            have hh := (le_div_iff₀ hc).mp hzle
            nlinarith
          have hzD : z ∈ D := by
            rw [hD]
            exact ⟨hDU hz, hzn⟩
          refine ⟨hzD, ?_⟩
          apply (div_le_iff_of_neg hzn).mpr
          have hh := (le_div_iff₀ hc).mp hzle
          nlinarith
      rw [heq]
      exact hcompact.inter_right (isClosed_le hu.continuous continuous_const)
    · have heq : {z ∈ D | -1 / u z ≤ c} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hz hzle
        have hp : 0 < -1 / u z := div_pos_of_neg_of_neg (by norm_num) (hneg z hz)
        linarith
      rw [heq]
      exact isCompact_empty

end KahlerExtension
