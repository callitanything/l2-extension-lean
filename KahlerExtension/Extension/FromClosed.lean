module

public import KahlerExtension.Extension.SectionTrace.ClosedTrace
public import KahlerExtension.Foundations.Pseudoconvex.Line
public import KahlerExtension.OhsawaTakegoshi.BoundedBelow
public import KahlerExtension.Ambient.FromClassical

/-!
# Section continuation from a closed zero extension

Lemma 7.1 and the deduction of Theorem 1.1 from pseudoconvexity of
the ambient region and the extension estimate there. The section
mass proof uses closedness directly, including for a fixed section.
Remark 7.2 follows for any cost that depends only on the closure.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric Module
open scoped NNReal ENNReal ContDiff

namespace KahlerExtension

universe u

section

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

variable {M E : Type*} [MetricSpace M] [CompleteSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}
  {G : Set E} {φ ψ : E → EReal}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Lemma 7.1 from closedness of the extension by zero. Let `D = range e` for an open embedding e of
a complete metric space with the path distance of the continuous nonnegative form `A`, and let the
extension of the form by zero be closed on the open set `G ⊇ D`. For every affine section and every
upper semicontinuous ψ < ∞ on `G` with ψ = φ on `D`, holomorphic functions on the section of `D`
with finite weighted integral continue to the section of `G` with the same weighted integral. -/
theorem IsFormDistance.continuation_of_closed (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E)
    (hG : IsOpen G) (hDG : range e ⊆ G) (hψ : UpperSemicontinuousOn ψ G)
    (hfinite : ∀ x ∈ G, ψ x < ⊤) (hφ : EqOn ψ φ (range e))
    (h : IsClosedZeroExtension μ (range e) G A) :
    HasSectionContinuation ν (sectionMap a L ⁻¹' range e) (sectionMap a L ⁻¹' G)
      (φ ∘ sectionMap a L) (ψ ∘ sectionMap a L) := by
  exact hd.continuation_of_trace he hA hp a L (stdOrthonormalBasis ℂ S)
    hG hDG hψ hfinite hφ (h.section_trace he.isOpen_range hA hp ν a L (stdOrthonormalBasis ℂ S))

/-- Remark 7.2. The estimate on `G` passes to `D = range e` with any cost that depends only
on the closure. -/
theorem IsFormDistance.extension_of_closure_cost (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContinuousOn A (range e)) (hp : ∀ x ∈ range e, ∀ v, 0 ≤ formValue (A x) v)
    (a : E) (L : S →ₗᵢ[ℂ] E)
    (hG : IsOpen G) (hDG : range e ⊆ G) (hGD : G ⊆ closure (range e))
    (hψ : UpperSemicontinuousOn ψ G) (hfinite : ∀ x ∈ G, ψ x < ⊤) (hφ : EqOn ψ φ (range e))
    (h : IsClosedZeroExtension μ (range e) G A) (cost : Set E → ℝ≥0)
    (hest : HasExtensionEstimate μ ν G (sectionMap a L) ψ (cost (closure G))) :
    HasExtensionEstimate μ ν (range e) (sectionMap a L) φ (cost (closure (range e))) := by
  have hcont := hd.continuation_of_closed (ν := ν) he hA hp a L hG hDG hψ hfinite hφ h
  have hc : HasNormPreservingContinuation ν (sectionMap a L ⁻¹' range e)
      (sectionMap a L ⁻¹' G) (φ ∘ sectionMap a L) (ψ ∘ sectionMap a L) := by
    intro f hf hfin
    obtain ⟨F, hF, hFf, _, hnorm⟩ := hcont.2.2 f hf hfin
    exact ⟨F, hF, hFf, hnorm⟩
  simpa only [closure_eq_of_sandwich hDG hGD] using
    hest.transfer he.isOpen_range.measurableSet hDG hφ hc

end

variable {E S : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
  {M : Type u} [MetricSpace M] [CompleteSpace M]
  {e : M → E} {A : E → E →L[ℂ] E}
  {cost : ℕ → ℝ → ℝ≥0} {k : ℕ}

/-- Theorem 1.1 for a metric model, conditional on the estimate for bounded pseudoconvex domains
with constant `cost k d`, and on pseudoconvexity of the ambient region in dimension at least two.
The estimate on `D = range e` has the constant `cost k (diam D)` in codimension k > 0 and the
constant 1 in codimension zero. -/
theorem IsOhsawaTakegoshiBound.of_closed_region (hot : IsOhsawaTakegoshiBound.{u} cost)
    (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContDiffOn ℝ 1 A (range e))
    (hp : ∀ x ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v)
    (hclosed : IsClassicallyClosed (range e) A)
    (hc : IsConnected (range e)) (hb : Bornology.IsBounded (range e))
    (hpc : 2 ≤ finrank ℂ E → IsPseudoconvex (ambientRegion (complexVolume E) (range e) A))
    (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal) (hφ : IsPSHOn φ (range e)) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) (range e) (sectionMap a L)
      φ (if k = 0 then 1 else cost k (diam (range e))) := by
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
    exact hasExtensionEstimate_codim_zero a L (by simpa [hk0] using hk) (range e) φ
  · simp only [hk0, ↓reduceIte]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hdim : finrank ℂ E = 1
    · exact hot.2 k hkpos hk (range e) (isPseudoconvex_of_finrank_one he.isOpen_range hb hdim)
        hc hb a L φ hφ
    · have hdim2 : 2 ≤ finrank ℂ E := by omega
      let G := ambientRegion (complexVolume E) (range e) A
      have hcomp := hd.isCompleteOnComponents he hc.isPreconnected
      have hweights := hclosed.extendsPSH_ambientRegion (μ := complexVolume E) hA hp hcomp
      have hG : IsPseudoconvex G := hpc hdim2
      have hDG : range e ⊆ G := hweights.1
      have hGD : G ⊆ closure (range e) := (ambientRegion_subset _ _ _).trans interior_subset
      obtain ⟨ψ, hψ, heq⟩ := hweights.2 φ hφ
      have hconn : IsConnected G := hc.subset_closure hDG hGD
      have htrace :=
        (isClosedZeroExtension_ambientRegion (complexVolume E) (range e) A).section_trace
          he.isOpen_range hA.continuousOn (formValue_nonneg_of_pos hp) (complexVolume S) a L
          (stdOrthonormalBasis ℂ S)
      apply hd.extension_of_trace he hA.continuousOn (formValue_nonneg_of_pos hp) a L
        (stdOrthonormalBasis ℂ S) hG.isOpen hb hDG hGD hψ.1 hψ.2.1 heq htrace (cost k)
      intro hGb
      exact hot.2 k hkpos hk G hG hconn hGb a L ψ hψ

end KahlerExtension
