module

public import KahlerExtension.Foundations.Weak.Weyl

/-!
# Local removal from small cutoffs

The predicate states both conclusions of Lemma 3.1(b) near the reached part of
a section. An intrinsic small-cutoff family on just one neighborhood of each
reached point is enough. Nullity and local holomorphic extension are conclusions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace KahlerExtension

section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]

/-- The two local conclusions of Lemma 3.1(b) on arbitrarily small
neighborhoods of the reached part of a section. -/
def HasLocalL2Removal (ν : Measure S) (X Y : Set S) : Prop :=
  ∀ x ∈ Y ∩ closure X, ∀ V ∈ 𝓝 x, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
    ν (U \ X) = 0 ∧ ∀ g : S → ℂ, DifferentiableOn ℂ g (U ∩ X) →
      (∫⁻ z in U ∩ X, ENNReal.ofReal (‖g z‖ ^ 2) ∂ν) < ∞ →
        ∃ G : S → ℂ, DifferentiableOn ℂ G U ∧ EqOn G g (U ∩ X)

end

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S]
  {ν : Measure S} {X Y : Set S}

/-- A family of small cutoffs for the test set B is also one for every subset of B. -/
theorem HasSmallCutoffs.mono {B B' : Set S} (h : HasSmallCutoffs ν X B)
    (hsub : B' ⊆ B) : HasSmallCutoffs ν X B' := by
  obtain ⟨χ, hχ, hlim, hw⟩ := h
  refine ⟨χ, hχ, hlim, ?_⟩
  intro v
  obtain ⟨w, hwi, hbound⟩ := hw v
  have hmeas : ν.restrict (B' ∩ X) ≤ ν.restrict (B ∩ X) :=
    Measure.restrict_mono (inter_subset_inter_left X hsub) le_rfl
  exact ⟨w, hwi.mono_set (inter_subset_inter_left X hsub), fun R hR => ae_mono hmeas (hbound R hR)⟩

variable [FiniteDimensional ℂ S] [BorelSpace S] [ν.IsAddHaarMeasure]

/-- If X is open and every point of Y ∩ closure X has a neighborhood with a family of small
cutoffs, then both local conclusions of Lemma 3.1(b) hold on arbitrarily small neighborhoods of
these points. -/
theorem local_removal_of_cutoffs (hX : IsOpen X)
    (hcut : ∀ x ∈ Y ∩ closure X, ∃ B ∈ 𝓝 x, HasSmallCutoffs ν X B) :
    HasLocalL2Removal ν X Y := by
  intro x hx V hV
  obtain ⟨B, hB, hsmall⟩ := hcut x hx
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hB)
  let U := ball x r
  have hUV : U ⊆ V := fun y hy => (hrsub hy).1
  have hUB : U ⊆ B := fun y hy => (hrsub hy).2
  have hU : IsOpen U := isOpen_ball
  have hxU : x ∈ U := mem_ball_self hr
  have hne : (U ∩ X).Nonempty := by
    obtain ⟨y, hyX, hyU⟩ := (mem_closure_iff_nhds.mp hx.2) U (hU.mem_nhds hxU)
    exact ⟨y, hyX, hyU⟩
  have hsmallU := hsmall.mono hUB
  refine ⟨U, hU, hxU, hUV, hsmallU.null hX hU (convex_ball x r) hne, ?_⟩
  intro g hg hgi
  have h2 : SquareIntegrableUpTo ν X U g := by
    intro K hK hKU
    exact lt_of_le_of_lt (lintegral_mono_set (inter_subset_inter_left X hKU)) hgi
  exact hsmallU.extend hX hU hg h2

end KahlerExtension
