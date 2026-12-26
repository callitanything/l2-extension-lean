module

public import OTConverse.Separation.LineCover

/-!
# Compactness of the family of lines meeting a bounded set

For Lemma 7.2 choose an anchor on the line and a unit direction. The
covering condition with arbitrary centers and a strict radius bound is
open in the parameters, including the thickness. Compactness first in
the line coordinate and then in the anchor and direction gives a
uniform thickness. Finally move the centers onto the section.
-/

public section

noncomputable section

open Metric Set Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def covered (X : Set E) (m : ℕ) (R r : ℝ) : Set ((E × E) × ℝ) :=
  {q | ∃ s : Finset ℂ, s.card ≤ m ∧ ∀ z ∈ closedBall (0 : ℂ) R,
    q.1.1 + z • q.1.2 ∈ cthickening q.2 X → ∃ c ∈ s, dist z c < r}

private theorem covered_open (X : Set E) (m : ℕ) (R r : ℝ) :
    IsOpen (covered X m R r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨s, hs, hp⟩
  let C := ⋃ c ∈ s, ball c r
  have hc : IsOpen C := isOpen_biUnion fun _ _ => isOpen_ball
  let W : Set (((E × E) × ℝ) × ℂ) :=
    {q | ENNReal.ofReal q.1.2 < infEDist (q.1.1.1 + q.2 • q.1.1.2) X} ∪ Prod.snd ⁻¹' C
  have hw : IsOpen W := by
    apply IsOpen.union _ (hc.preimage continuous_snd)
    exact isOpen_lt (ENNReal.continuous_ofReal.comp (by fun_prop)) (continuous_infEDist.comp (by fun_prop))
  have hi : {p} ×ˢ closedBall (0 : ℂ) R ⊆ W := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    obtain rfl : q = p := hq
    by_cases h : q.1.1 + z • q.1.2 ∈ cthickening q.2 X
    · obtain ⟨c, hc, hzc⟩ := hp z hz h
      exact Or.inr (mem_iUnion₂.mpr ⟨c, hc, mem_ball.mpr hzc⟩)
    · exact Or.inl (lt_of_not_ge (fun hh => h (mem_cthickening_iff.mpr hh)))
  obtain ⟨U, V, hU, _, hu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hw hi
  apply mem_of_superset (hU.mem_nhds (hu (mem_singleton p)))
  intro q hq
  refine ⟨s, hs, ?_⟩
  intro z hz h
  have h' := huv (show (q, z) ∈ U ×ˢ V from ⟨hq, hv hz⟩)
  rcases h' with ht | ht
  · exact (not_lt_of_ge (mem_cthickening_iff.mp h) ht).elim
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp (show z ∈ C from ht)
    exact ⟨c, hc, mem_ball.mp hzc⟩

private theorem covered_uniform [ProperSpace E] {X K : Set E} {m : ℕ}
    (hX : IsCompact X) (h : HasFiniteSections X m) (hK : IsCompact K)
    (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ closedBall (0 : ℝ) η, ∀ p ∈ K, ∀ v : E, ‖v‖ = 1 →
      ((p, v), t) ∈ covered X m R r := by
  have hi : (K ×ˢ sphere (0 : E) 1) ×ˢ {(0 : ℝ)} ⊆ covered X m R r := by
    rintro ⟨⟨p, v⟩, t⟩ ⟨⟨_, hv⟩, ht⟩
    have hv' : ‖v‖ = 1 := by simpa using (show v ∈ sphere (0 : E) 1 from hv)
    obtain ⟨s, hs, hh⟩ := h p v (norm_ne_zero_iff.mp (hv' ▸ one_ne_zero))
    obtain rfl : t = 0 := ht
    refine ⟨s, hs, ?_⟩
    intro z _ hz
    have hz' : p + z • v ∈ X := by simpa [cthickening_zero, hX.isClosed.closure_eq] using hz
    exact ⟨z, hh z hz', by simpa using hr⟩
  obtain ⟨U, V, _, hV, hu, hv, huv⟩ := generalized_tube_lemma
    (hK.prod (isCompact_sphere _ _)) isCompact_singleton (covered_open X m R r) hi
  obtain ⟨η, hη, hηV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hv (mem_singleton _)))
  refine ⟨η, hη, ?_⟩
  intro t ht p hp v hv
  exact huv ⟨hu ⟨hp, by simpa using hv⟩, hηV ht⟩

/-- Lemma 7.2. A compact set with a uniform bound on the cardinalities
of its line sections has thin closed neighborhoods covered on each line
by the same number of discs of any prescribed positive radius. -/
theorem uniform_line_cover [FiniteDimensional ℂ E] {X : Set E} {m : ℕ}
    (hX : IsCompact X) (h : HasFiniteSections X m) (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → t ≤ η → HasLineCovers (cthickening t X) m r := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let K := cthickening 1 X
  have hK : IsCompact K := hX.cthickening
  obtain ⟨η, hη, hh⟩ := covered_uniform hX h hK (diam K) (half_pos hr)
  refine ⟨min η 1, lt_min hη one_pos, ?_⟩
  intro t ht ht'
  have hin : cthickening t X ⊆ K := cthickening_mono (ht'.trans (min_le_right _ _)) X
  have htη : t ∈ closedBall (0 : ℝ) η := by
    simpa [Real.dist_eq, abs_of_nonneg ht] using (ht'.trans (min_le_left _ _))
  apply HasLineCovers.of_cover
  intro a L
  by_cases hn : (sectionMap a L ⁻¹' cthickening t X).Nonempty
  · obtain ⟨z, hz⟩ := hn
    let p := sectionMap a L z
    have hp : p ∈ K := hin hz
    obtain ⟨s, hs, hcov⟩ := hh t htη p hp (L 1) (by simp)
    refine ⟨s.image (fun c => c + z), Finset.card_image_le.trans hs, ?_⟩
    intro w hw
    have hdiff : w - z ∈ closedBall (0 : ℂ) (diam K) := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← (sectionMap_isometry a L).dist_eq]
      exact dist_le_diam_of_mem hK.isBounded (hin hw) hp
    have heq : p + (w - z) • L 1 = sectionMap a L w := by
      rw [← map_smul, smul_eq_mul, mul_one]
      simp [p, sectionMap, map_sub]
    obtain ⟨c, hc, hl⟩ := hcov (w - z) hdiff (show p + (w - z) • L 1 ∈ cthickening t X
      from heq.symm ▸ hw)
    refine ⟨c + z, Finset.mem_image_of_mem _ hc, ?_⟩
    simpa only [sub_add_cancel, dist_add_right] using
      (show dist (w - z + z) (c + z) < r / 2 by rwa [dist_add_right])
  · exact ⟨∅, by simp, fun w hw => (hn ⟨w, hw⟩).elim⟩

end OTConverse
