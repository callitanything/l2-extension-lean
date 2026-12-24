module

public import KahlerExtension.Cutoffs.Metric.Length
public import KahlerExtension.Cutoffs.Metric.Proper

/-!
# Compactness of metric balls

A Hopf–Rinow argument for Lemma 3.1 of the manuscript. Stopping an almost
minimizing path when it reaches a prescribed distance gives the intermediate
point needed for properness. The proof does not require geodesics.
-/

public section

open MeasureTheory Set Topology Metric

namespace KahlerExtension

variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}

/-- Let M carry the path distance of a form continuous on the image of e. For 0 ≤ r ≤ dist x y
and ε > 0 there is a point z with dist x z ≤ r and dist z y ≤ dist x y - r + ε. -/
theorem IsFormDistance.almost_between (hd : IsFormDistance e A)
    (he : Continuous e) (hA : ContinuousOn A (range e)) (x y : M) (r : ℝ)
    (hr : 0 ≤ r) (hry : r ≤ dist x y) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, dist x z ≤ r ∧ dist z y ≤ dist x y - r + ε := by
  obtain ⟨L, ⟨a, b, γ, v, hab, hγa, hγb, hγ, hv, hder, hL⟩, hshort⟩ := hd.exists_cost_lt x y hε
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc a b) :=
    continuous_dist.continuousOn.comp (continuousOn_const.prodMk hγ) (mapsTo_univ _ _)
  have hm : r ∈ Icc ((fun t => dist x (γ t)) a) ((fun t => dist x (γ t)) b) := by
    simp [hγa, hγb, hr, hry]
  obtain ⟨t, ht, htval⟩ := intermediate_value_Icc hab hc hm
  have hsub1 : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hsub2 : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
  have hd1 := hd.dist_le_length ht.1 (hγ.mono hsub1) (hv.mono hsub1)
    (fun s hs => (hder s (hsub1 hs)).mono hsub1)
  have hd2 := hd.dist_le_length ht.2 (hγ.mono hsub2) (hv.mono hsub2)
    (fun s hs => (hder s (hsub2 hs)).mono hsub2)
  have hAγ : ContinuousOn (fun s => A (e (γ s))) (Icc a b) :=
    hA.comp (he.continuousOn.comp hγ (mapsTo_univ _ _)) (fun s hs => ⟨γ s, rfl⟩)
  have hspeed : ContinuousOn (fun s => Real.sqrt (2 * formValue (A (e (γ s))) (v s))) (Icc a b) := by
    unfold formValue
    exact (continuousOn_const.mul ((hv.inner (𝕜 := ℂ) (hAγ.clm_apply hv)).re)).sqrt
  have hi1 := (hspeed.mono hsub1).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hi2 := (hspeed.mono hsub2).intervalIntegrable_of_Icc (μ := volume) ht.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  refine ⟨γ t, ?_, ?_⟩
  · exact le_of_eq htval
  · rw [hγa] at hd1
    rw [hγb] at hd2
    change dist x (γ t) = r at htval
    linarith

/-- A complete metric space with the path distance of a continuous form, openly embedded in a
finite-dimensional space, has compact closed balls. -/
theorem IsFormDistance.properSpace [CompleteSpace M] [FiniteDimensional ℂ E]
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) : ProperSpace M := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace M := he.locallyCompactSpace
  exact properSpace_of_almost_between (fun x y r hr hry ε hε => hd.almost_between he.continuous hA x y r hr hry ε hε)

end KahlerExtension
