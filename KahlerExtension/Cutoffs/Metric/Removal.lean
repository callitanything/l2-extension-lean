module

public import KahlerExtension.Cutoffs.Metric.Complete
public import KahlerExtension.Cutoffs.Metric.Radius
public import KahlerExtension.Foundations.AffineSection.Affine
public import KahlerExtension.Cutoffs.Distance.Trace
public import KahlerExtension.Foundations.Weak.Weyl

/-!
# Removal on an affine section of a complete domain

Lemma 3.1(b) of the manuscript. Finite trace mass is taken in the coordinates
of the section. The local extension conclusion also applies to open sets
that do not meet the domain, and needs no convexity.
-/

public section

open Set MeasureTheory Topology
open scoped ENNReal

namespace KahlerExtension

variable {M E : Type*} [MetricSpace M] [CompleteSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ} {B : Set S}

/-- Let M be nonempty and complete with the path distance of a continuous nonnegative form, openly
embedded in E. If the restricted form has finite trace mass on the part of the open set B in the
affine section of the domain, the section has a family of small cutoffs for B. -/
theorem IsFormDistance.section_cutoffs [Nonempty M]
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    (hB : IsOpen B) (hm : (∫⁻ x in B ∩ (sectionMap a L ⁻¹' range e),
      ENNReal.ofReal (traceDensity b (formValue ∘ sectionForm a L A) x) ∂ν) < ∞) :
    HasSmallCutoffs ν (sectionMap a L ⁻¹' range e) B := by
  obtain ⟨p⟩ := ‹Nonempty M›
  let : ProperSpace M := hd.properSpace he hA
  let T := sectionMap a L ⁻¹' range e
  let ρ := formRadius e p ∘ sectionMap a L
  let Q := sectionForm a L A
  have hT : IsOpen T := he.isOpen_range.preimage (sectionMap_isometry a L).continuous
  have hQ : ContinuousOn Q T := sectionForm_continuousOn hA a L
  have hQpos : ∀ x ∈ T, ∀ v, 0 ≤ formValue (Q x) v := by
    intro x hx v
    rw [sectionForm_apply]
    exact hp _ hx (L v)
  have hseg : HasSegmentBound T (formValue ∘ Q) ρ :=
    (hd.segmentBound he.isEmbedding hA p).section a L
  apply smallCutoffs_of_trace hT hB b hQ hQpos hm (hseg.locallyLipschitzOn hT hQ)
  · intro x hx
    exact formRadius_nonneg e p _
  · intro R hR
    exact compact_sublevel_section (compact_formRadius_sublevel he.isEmbedding p R) a L
  · exact hseg.speed hT hQ

/-- Lemma 3.1(b) on the affine section a + L(S) of a complete domain, for an open set B of the
section with finite trace mass of the restricted form. If B is convex and meets the domain, its
part outside the domain is null for the measure of the section. Holomorphic functions on the part
of B in the domain with square integrals finite up to the hole extend holomorphically to B,
without convexity. -/
theorem IsFormDistance.section_removal [Nonempty M]
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    (hB : IsOpen B) (hm : (∫⁻ x in B ∩ (sectionMap a L ⁻¹' range e),
      ENNReal.ofReal (traceDensity b (formValue ∘ sectionForm a L A) x) ∂ν) < ∞) :
    (Convex ℝ B → (B ∩ (sectionMap a L ⁻¹' range e)).Nonempty →
      ν (B \ (sectionMap a L ⁻¹' range e)) = 0) ∧
    ∀ h : S → ℂ, DifferentiableOn ℂ h (B ∩ (sectionMap a L ⁻¹' range e)) →
      SquareIntegrableUpTo ν (sectionMap a L ⁻¹' range e) B h →
      ∃ F : S → ℂ, DifferentiableOn ℂ F B ∧ EqOn F h (B ∩ (sectionMap a L ⁻¹' range e)) := by
  have hD : IsOpen (sectionMap a L ⁻¹' range e) :=
    he.isOpen_range.preimage (sectionMap_isometry a L).continuous
  have hcut := hd.section_cutoffs he hA hp a L b hB hm
  exact ⟨fun hc hne => hcut.null hD hB hc hne,
    fun h hh h2 => hcut.extend hD hB hh h2⟩

end KahlerExtension
