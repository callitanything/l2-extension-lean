module

public import KahlerExtension.Foundations.Pseudoconvex.Barrier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The negative logarithm of the distance to the complement

In Lemma 5.6 boundedness supplies compactness of sublevels.
The distance function is only used on the given open set.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E}

/-- Real-valued on the open set with nonempty complement. -/
def logBarrier (G : Set E) (x : E) : ℝ := -Real.log (infDist x Gᶜ)

omit [NormedSpace ℂ E] in
/-- For an open set `G` with nonempty complement the function -log dist(x, Gᶜ) is continuous on
`G`. -/
theorem continuousOn_logBarrier (hG : IsOpen G) (hne : Gᶜ.Nonempty) :
    ContinuousOn (logBarrier G) G := by
  unfold logBarrier
  apply ((continuous_infDist_pt Gᶜ).continuousOn.log ?_).neg
  intro x hx
  exact ne_of_gt ((hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx))

omit [NormedSpace ℂ E] in
/-- For a bounded open set `G` with nonempty complement the sublevel sets of -log dist(x, Gᶜ) in
`G` are compact. -/
theorem logBarrier_sublevel [ProperSpace E] (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (c : ℝ) :
    IsCompact {x ∈ G | logBarrier G x ≤ c} := by
  have heq : {x ∈ G | logBarrier G x ≤ c} =
      {x | Real.exp (-c) ≤ infDist x Gᶜ} := by
    ext x
    constructor
    · rintro ⟨hx, hbound⟩
      have hp : 0 < infDist x Gᶜ :=
        (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
      apply (Real.le_log_iff_exp_le hp).mp
      change -Real.log (infDist x Gᶜ) ≤ c at hbound
      linarith
    · intro hx
      change Real.exp (-c) ≤ infDist x Gᶜ at hx
      have hxG : x ∈ G := by
        by_contra hn
        have hz : infDist x Gᶜ = 0 := infDist_zero_of_mem hn
        rw [hz] at hx
        exact (not_le_of_gt (Real.exp_pos _)) hx
      have hp : 0 < infDist x Gᶜ :=
        (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hxG)
      refine ⟨hxG, ?_⟩
      have hh := (Real.le_log_iff_exp_le hp).mpr hx
      change -Real.log (infDist x Gᶜ) ≤ c
      linarith
  rw [heq]
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact isClosed_le continuous_const (continuous_infDist_pt Gᶜ)
  · apply hb.subset
    intro x hx
    by_contra hn
    have hz : infDist x Gᶜ = 0 := infDist_zero_of_mem hn
    change Real.exp (-c) ≤ infDist x Gᶜ at hx
    rw [hz] at hx
    exact (not_le_of_gt (Real.exp_pos _)) hx

/-- If a bounded open set `G` with nonempty complement is not pseudoconvex, then -log dist(x, Gᶜ)
is not plurisubharmonic on `G`. -/
theorem logBarrier_not_psh [ProperSpace E] (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (hn : ¬ IsPseudoconvex G) :
    ¬ IsPSHOn (fun z => (logBarrier G z : EReal)) G := by
  intro hp
  exact hn ⟨hG, logBarrier G, continuousOn_logBarrier hG hne, hp,
    logBarrier_sublevel hG hne hb⟩

end KahlerExtension
