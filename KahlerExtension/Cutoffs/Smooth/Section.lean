module

public import KahlerExtension.Cutoffs.Smooth.CompletePlateau
public import KahlerExtension.Cutoffs.Smooth.Exhaust

/-!
# Application of the smooth construction to any affine section

The conclusion required from Remark 3.2 and Lemma 3.1(a) follows
by first restricting the segment comparison and the compact sublevels.
No null exceptional set in the ambient space has to be restricted.
-/

public section

noncomputable section

open Set Filter Topology

namespace KahlerExtension

variable {M E : Type*} [MetricSpace M] [CompleteSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]

/-- Let M be nonempty and complete with the path distance of a continuous positive definite form,
openly embedded in E. Then every affine section a + L(S) of the image has a sequence of smooth
cutoffs as in Lemma 3.1(a) for the restricted form. -/
theorem IsFormDistance.section_smooth_cutoffs [Nonempty M]
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e))
    (hp : ∀ z ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    HasSmoothCutoffs (sectionMap a L ⁻¹' range e) (sectionForm a L A) := by
  obtain ⟨p⟩ := ‹Nonempty M›
  let : ProperSpace M := hd.properSpace he hA
  let T := sectionMap a L ⁻¹' range e
  let ρ := formRadius e p ∘ sectionMap a L
  let Q := sectionForm a L A
  have hT : IsOpen T := he.isOpen_range.preimage (sectionMap_isometry a L).continuous
  have hQ : ContinuousOn Q T := sectionForm_continuousOn hA a L
  have hQpos : ∀ x ∈ T, ∀ v : S, v ≠ 0 → 0 < formValue (Q x) v := by
    intro x hx v hv
    rw [sectionForm_apply]
    apply hp _ hx (L v)
    intro hzero
    apply hv
    apply L.injective
    simpa using hzero
  have hseg : HasSegmentBound T (formValue ∘ Q) ρ :=
    (hd.segmentBound he.isEmbedding hA p).section a L
  have hc : ∀ R, 0 < R → IsCompact (T ∩ {z | ρ z ≤ R}) := by
    intro R hR
    exact compact_sublevel_section (compact_formRadius_sublevel he.isEmbedding p R) a L
  exact (hseg.plateaus hT hQ hQpos hc).sequence hT

end KahlerExtension
