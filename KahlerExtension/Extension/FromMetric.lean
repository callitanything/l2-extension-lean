module

public import KahlerExtension.Cutoffs.Metric.Removal
public import KahlerExtension.Cutoffs.LocalRemoval
public import KahlerExtension.Extension.Connect

/-!
# From the metric and local trace mass to the estimate

The first part of Lemma 7.1 of the manuscript provides the
trace input. All integrals and neighborhoods on a section
use its own dimension, metric and measure.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ}

/-- The full conclusion of Lemma 7.1, including the zero choice away
from the reached part of the section. -/
def HasSectionContinuation (ν : Measure S) (X Y : Set S) (φ ψ : S → EReal) : Prop :=
  IsClopen {y : Y | (y : S) ∈ closure X} ∧ ν ((Y ∩ closure X) \ X) = 0 ∧
  ∀ f : S → ℂ, DifferentiableOn ℂ f X → weightedIntegral ν X f φ < ∞ →
    ∃ F : S → ℂ, DifferentiableOn ℂ F Y ∧ EqOn F f X ∧ EqOn F 0 (Y \ (Y ∩ closure X)) ∧
      weightedIntegral ν Y F ψ = weightedIntegral ν X f φ

variable {M E : Type*} [MetricSpace M] [CompleteSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}
  {G : Set E} {φ ψ : E → EReal}

/-- Let `D = range e` for an open embedding e of a complete metric space with the path distance of
the continuous nonnegative form `A`. If the restriction of the form to an affine section has
finite trace mass near each point of the section of `G` in the closure of the section of `D`, then
square-integrable holomorphic functions extend locally across the missing part of the section,
which is locally a null set. -/
theorem IsFormDistance.removal_of_trace (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    (hm : HasLocalTraceMass ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      b (sectionForm a L A)) :
    HasLocalL2Removal ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G) := by
  have hX : IsOpen (sectionMap a L ⁻¹' range e) :=
    he.isOpen_range.preimage (sectionMap_isometry a L).continuous
  apply local_removal_of_cutoffs hX
  intro x hx
  obtain ⟨B, hB, hxB, hmass⟩ := hm x hx
  obtain ⟨_, p, _⟩ := closure_nonempty_iff.mp ⟨x, hx.2⟩
  have : Nonempty M := ⟨p⟩
  exact ⟨B, hB.mem_nhds hxB, hd.section_cutoffs he hA hp a L b hB hmass⟩

/-- The conclusion of Lemma 7.1 from finite local trace mass on the affine section, under the
hypotheses of `IsFormDistance.removal_of_trace`. Here `G ⊇ range e` is open, and ψ < ∞ is upper
semicontinuous on `G` and equal to φ on `range e`. -/
theorem IsFormDistance.continuation_of_trace (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    (hG : IsOpen G) (hDG : range e ⊆ G) (hψ : UpperSemicontinuousOn ψ G)
    (hfinite : ∀ x ∈ G, ψ x < ⊤) (hφ : EqOn ψ φ (range e))
    (hm : HasLocalTraceMass ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      b (sectionForm a L A)) :
    HasSectionContinuation ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      (φ ∘ sectionMap a L) (ψ ∘ sectionMap a L) := by
  let X := sectionMap a L ⁻¹' range e
  let Y := sectionMap a L ⁻¹' G
  have hmap : Continuous (sectionMap a L) := (sectionMap_isometry a L).continuous
  have hX : IsOpen X := he.isOpen_range.preimage hmap
  have hY : IsOpen Y := hG.preimage hmap
  have hXY : X ⊆ Y := preimage_mono hDG
  have hψ' : UpperSemicontinuousOn (ψ ∘ sectionMap a L) Y :=
    hψ.comp hmap.continuousOn (fun _ hx => hx)
  have hfin : ∀ x ∈ Y, (ψ ∘ sectionMap a L) x < ⊤ := fun x hx => hfinite _ hx
  have hφ' : EqOn (ψ ∘ sectionMap a L) (φ ∘ sectionMap a L) X := fun x hx => hφ hx
  have hloc := hd.removal_of_trace he hA hp a L b hm
  have hz : weightedIntegral ν X (0 : S → ℂ) (φ ∘ sectionMap a L) < ∞ := by
    simp [weightedIntegral]
  obtain ⟨hc, hn, _⟩ := continuation_of_local hX hY hXY hψ' hfin hφ' hloc
    (differentiableOn_const (c := (0 : ℂ))) hz
  refine ⟨hc, hn, ?_⟩
  intro f hf hfi
  exact (continuation_of_local hX hY hXY hψ' hfin hφ' hloc hf hfi).2.2

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- Transfer of the extension estimate from `G` to `D = range e` with finite local trace mass on
the affine section. The set `D` is bounded, `D ⊆ G ⊆ closure D`, and the constant `cost (diam G)`
for `G` becomes `cost (diam D)` for `D`, which is the same number. -/
theorem IsFormDistance.extension_of_trace (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    (hG : IsOpen G) (hb : Bornology.IsBounded (range e))
    (hDG : range e ⊆ G) (hGD : G ⊆ closure (range e))
    (hψ : UpperSemicontinuousOn ψ G) (hfinite : ∀ x ∈ G, ψ x < ⊤) (hφ : EqOn ψ φ (range e))
    (hm : HasLocalTraceMass ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      b (sectionForm a L A))
    (cost : ℝ → ℝ≥0)
    (hest : Bornology.IsBounded G →
      HasExtensionEstimate μ ν G (sectionMap a L) ψ (cost (Metric.diam G))) :
    HasExtensionEstimate μ ν (range e) (sectionMap a L) φ (cost (Metric.diam (range e))) := by
  exact extension_with_same_constant he.isOpen_range hG hb hDG hGD
    (sectionMap_isometry a L).continuous hψ hfinite hφ
    (hd.removal_of_trace he hA hp a L b hm) cost hest

end KahlerExtension
