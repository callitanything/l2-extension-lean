module

public import KahlerExtension.Cutoffs.LocalRemoval
public import KahlerExtension.Cutoffs.LocalExtension
public import KahlerExtension.Foundations.ExtensionEstimate
public import KahlerExtension.Foundations.WeightedIntegral
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuation on a fixed section

This is the implication in Lemma 7.1 of the manuscript after the local
applications of Lemma 3.1. Work in affine coordinates on the section.
The measure is intrinsic to the section. The local input below asks for
arbitrarily small neighborhoods with null holes and unweighted holomorphic
removability. The geometric proof of that input is outside this theorem.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [μ.IsOpenPosMeasure] {X Y : Set E} {f : E → ℂ} {φ ψ : E → EReal}

/-- From local unweighted removability on one section to pointwise
holomorphic continuation and the weighted identity (7.1). Only upper
semicontinuity and exclusion of positive infinity are needed of the
extended weight. It may be identically negative infinity on a component. -/
theorem continuation_of_local (hX : IsOpen X) (hY : IsOpen Y) (hXY : X ⊆ Y)
    (hψ : UpperSemicontinuousOn ψ Y) (hfinite : ∀ x ∈ Y, ψ x < ⊤) (hφ : EqOn ψ φ X)
    (hloc : ∀ x ∈ Y ∩ closure X, ∀ V ∈ 𝓝 x, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      μ (U \ X) = 0 ∧ ∀ g : E → ℂ, DifferentiableOn ℂ g (U ∩ X) →
        (∫⁻ z in U ∩ X, ENNReal.ofReal (‖g z‖ ^ 2) ∂μ) < ∞ →
          ∃ G : E → ℂ, DifferentiableOn ℂ G U ∧ EqOn G g (U ∩ X))
    (hf : DifferentiableOn ℂ f X) (hint : weightedIntegral μ X f φ < ∞) :
    IsClopen {y : Y | (y : E) ∈ closure X} ∧ μ ((Y ∩ closure X) \ X) = 0 ∧
      ∃ F : E → ℂ, DifferentiableOn ℂ F Y ∧ EqOn F f X ∧ EqOn F 0 (Y \ (Y ∩ closure X)) ∧
        weightedIntegral μ Y F ψ = weightedIntegral μ X f φ := by
  classical
  have htop : ∀ x ∈ Y ∩ closure X, ∃ U, IsOpen U ∧ x ∈ U ∧ μ (U \ X) = 0 := by
    intro x hx
    obtain ⟨U, hU, hxU, _, hnull, _⟩ := hloc x hx univ Filter.univ_mem
    exact ⟨U, hU, hxU, hnull⟩
  obtain ⟨hopen, hnull⟩ := open_and_null_of_locally_null hY htop
  have hlocal : ∀ x ∈ Y ∩ closure X, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ X) := by
    intro x hx
    obtain ⟨c, hc, _⟩ := EReal.exists_between_coe_real (hfinite x hx.1)
    have hv : {z | ψ z < (c : EReal)} ∈ 𝓝 x := by
      have hv' := hψ x hx.1 (c : EReal) hc
      rw [nhdsWithin_eq_nhds.mpr (hY.mem_nhds hx.1)] at hv'
      exact hv'
    obtain ⟨U, hU, hxU, hUV, _, hrem⟩ := hloc x hx _ hv
    refine ⟨U, hU, hxU, ?_⟩
    apply hrem f (hf.mono inter_subset_right)
    have hb : ∀ z ∈ U ∩ X, φ z ≤ (c : EReal) := by
      intro z hz
      rw [← hφ hz.2]
      exact le_of_lt (hUV hz.1)
    have hi := unweighted_le_of_le (μ := μ) (f := f) (φ := φ)
      (hU.inter hX).measurableSet hb
    have hm := weightedIntegral_mono_set (μ := μ) (f := f) (φ := φ)
      (X := U ∩ X) (Y := X) inter_subset_right
    have hm' : EReal.exp (c : EReal) * weightedIntegral μ (U ∩ X) f φ ≤
        EReal.exp (c : EReal) * weightedIntegral μ X f φ := by gcongr
    have hcfin : EReal.exp (c : EReal) < ∞ := by simp [EReal.exp_coe]
    exact lt_of_le_of_lt (hi.trans hm') (ENNReal.mul_lt_top hcfin hint)
  obtain ⟨F, hF, hFf, hFzero⟩ :=
    exists_holomorphic_extension_of_local hXY hY hopen hlocal
  refine ⟨⟨?_, ?_⟩, hnull, F, hF, hFf, hFzero, ?_⟩
  · exact isClosed_closure.preimage continuous_subtypeVal
  · have heq : {y : Y | (y : E) ∈ closure X} = Subtype.val ⁻¹' (Y ∩ closure X) := by
      ext y; simp
    rw [heq]
    exact hopen.preimage continuous_subtypeVal
  · exact weightedIntegral_eq_of_zero_off hX.measurableSet hY.measurableSet hXY
      hnull hFf hφ hFzero

/-- Assume local L² removal for the open sets X ⊆ Y of the section, and let ψ be upper
semicontinuous on Y, less than +∞ there, and equal to φ on X. Then every holomorphic f on X with
finite weighted integral for φ extends holomorphically to Y with the same weighted integral for
ψ. -/
theorem HasLocalL2Removal.continuation
    (h : HasLocalL2Removal μ X Y) (hX : IsOpen X) (hY : IsOpen Y) (hXY : X ⊆ Y)
    (hψ : UpperSemicontinuousOn ψ Y)
    (hfinite : ∀ x ∈ Y, ψ x < ⊤) (hφ : EqOn ψ φ X) :
    HasNormPreservingContinuation μ X Y φ ψ := by
  intro f hf hfin
  obtain ⟨_, _, F, hF, hFf, _, hnorm⟩ :=
    continuation_of_local hX hY hXY hψ hfinite hφ h hf hfin
  exact ⟨F, hF, hFf, hnorm⟩

end KahlerExtension
