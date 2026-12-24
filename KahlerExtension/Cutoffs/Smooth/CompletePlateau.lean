module

public import KahlerExtension.Cutoffs.Smooth.Defs
public import KahlerExtension.Cutoffs.Smooth.One
public import KahlerExtension.Cutoffs.Metric.Complete
public import KahlerExtension.Cutoffs.Metric.Radius

/-!
# A smooth cutoff on a complete coordinate domain

Choose the radius to cover a prescribed compact set and to satisfy
(3.1). The complete distance supplies a continuous function with compact
sublevels and the required segment comparison.
-/

public section

noncomputable section

open Set Metric Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E} {ρ : E → ℝ}
  [MeasurableSpace E] [BorelSpace E]

/-- Let the form be continuous and positive definite on the open set D, and let ρ have the
segment bound for it and compact sublevels in D. Then for every index n and compact K in D there
is a smooth cutoff of index n that equals one on K. -/
theorem HasSegmentBound.plateaus (hs : HasSegmentBound D (formValue ∘ A) ρ)
    (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v)
    (hc : ∀ s, 0 < s → IsCompact (D ∩ {z | ρ z ≤ s})) :
    HasSmoothPlateaus D A := by
  intro n K hK hKD
  have hρ : ContinuousOn ρ K := (hs.locallyLipschitzOn hD hA).continuousOn.mono hKD
  obtain ⟨M, hM⟩ := hK.bddAbove_image hρ
  let R : ℝ := max (2 * (2 : ℝ) ^ n) (2 * max M 0)
  have hRn : 2 * (2 : ℝ) ^ n ≤ R := le_max_left _ _
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hRn
  have hbound : ∀ z ∈ K, ρ z ≤ R / 2 := by
    intro z hz
    have hzM : ρ z ≤ M := hM ⟨z, hz, rfl⟩
    have hR' : 2 * max M 0 ≤ R := le_max_right _ _
    linarith [le_max_left M 0]
  obtain ⟨χ, hχ, hχc, hχD, hχb, hχ1, hχd⟩ := hs.smooth_cutoff hD hA hp hc hR
  refine ⟨χ, ?_, ?_⟩
  · apply isSmoothCutoff_of_fderiv_bound hχ hχc hχD hχb ?_ hRn hχd
    intro x hx v
    by_cases hv : v = 0
    · subst v
      simp [formValue]
    · exact (hp x hx v hv).le
  · intro z hz
    exact hχ1 z (hKD hz) (hbound z hz)

variable {M : Type*} [MetricSpace M] [CompleteSpace M] {e : M → E}

/-- Let M be nonempty and complete with the path distance of a continuous positive definite form,
openly embedded in E. Then its image has smooth cutoffs of every index with prescribed compact
plateau. -/
theorem IsFormDistance.smooth_plateaus [Nonempty M]
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e))
    (hp : ∀ z ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v) :
    HasSmoothPlateaus (range e) A := by
  obtain ⟨p⟩ := ‹Nonempty M›
  let : ProperSpace M := hd.properSpace he hA
  apply (hd.segmentBound he.isEmbedding hA p).plateaus he.isOpen_range hA hp
  intro s hs
  exact compact_formRadius_sublevel he.isEmbedding p s

end KahlerExtension
