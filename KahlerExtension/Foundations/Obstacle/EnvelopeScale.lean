module

public import KahlerExtension.Foundations.Obstacle.BarrierScale
public import KahlerExtension.Foundations.Obstacle.FreeEnvelope
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# A common inner sphere for all compact cores

In Lemma 2.2 choose the sphere before the core or the set
on which the mass will be tested.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {p : E} {r : ℝ} {A : Set E}

/-- Let `A` and `S` be compact subsets of `ball p r`. There is a radius `s < r`, chosen first,
such that `A` and `S` lie in `ball p s` and the following holds for every compact `F` in the
interior of `A`. For some `C > 0` there is a nonnegative continuous plurisubharmonic function `u`
on the whole space with second differences bounded above with constant `C`, with `u ≤ 1` on
`closedBall p r`, `u ≥ 1/2` on the sphere of radius `s`, support disjoint from `F`, and the
comparison property `HasFreeComparison` on the complement of `A`. -/
theorem exists_inner_envelope (hr : 0 < r) (hA : IsCompact A) (hAr : A ⊆ ball p r)
    (hS : IsCompact S) (hSr : S ⊆ ball p r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ A ⊆ ball p s ∧ S ⊆ ball p s ∧
      ∀ F : Set E, IsCompact F → F ⊆ interior A →
        ∃ C : ℝ, 0 < C ∧ ∃ u : E → ℝ, Continuous u ∧
          IsPSHOn (fun z => (u z : EReal)) univ ∧ HasUpperDifference C u ∧
          (∀ z, 0 ≤ u z) ∧ (∀ z ∈ closedBall p r, u z ≤ 1) ∧
          (∀ z ∈ sphere p s, 1 / 2 ≤ u z) ∧ (∀ z ∈ F, z ∉ tsupport u) ∧
          HasFreeComparison Aᶜ u := by
  obtain ⟨t, ⟨ht, htr⟩, htAS⟩ := exists_pos_lt_subset_ball hr (hA.union hS).isClosed (union_subset hAr hSr)
  obtain ⟨s, R, H, τ, htR, hRs, hsr, hrH, hτ, hτH, hτs⟩ := exists_barrier_scale ht htr
  refine ⟨s, by linarith, hsr, ?_, ?_, ?_⟩
  · exact (subset_union_left.trans htAS).trans (ball_subset_ball (le_of_lt (htR.trans hRs)))
  · exact (subset_union_right.trans htAS).trans (ball_subset_ball (le_of_lt (htR.trans hRs)))
  · intro F hF hFA
    obtain ⟨O, hO, hFO, hOA, hOc⟩ := exists_open_between_and_isCompact_closure hF isOpen_interior hFA
    have hAt : A ⊆ ball p t := subset_union_left.trans htAS
    obtain ⟨C, hC, u, hu, hp, hd, h0, h1, hb, hz, hfree⟩ :=
      exists_free_envelope ht htR hRs hsr hrH hτ hτH hτs hAt hOc hOA
    refine ⟨C, hC, u, hu, hp, hd, h0, h1, hb, ?_, hfree⟩
    intro z hzF
    have hzO : z ∈ O := hFO hzF
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hO.mem_nhds hzO] with y hy
    exact hz y (subset_closure hy)

end KahlerExtension
