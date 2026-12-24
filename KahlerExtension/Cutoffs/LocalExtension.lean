module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The part of a section reached by holomorphic data

In Lemma 7.1 of the manuscript the intrinsic section is a complex normed
space in affine coordinates. Its open sets are X and Y. The closure of X
relative to Y is represented in these coordinates by Y ∩ closure X.
The local statements below are inputs from Lemma 3.1, not consequences
of an ambient null-set assertion.
-/

public section

open MeasureTheory Set Topology

namespace KahlerExtension

section Topology

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {X Y : Set E}

/-- Locally null holes force the reached part to be open and its holes to
be null. Relative closedness follows from the definition of the reached part. -/
theorem open_and_null_of_locally_null (hY : IsOpen Y)
    (hloc : ∀ x ∈ Y ∩ closure X, ∃ U, IsOpen U ∧ x ∈ U ∧ μ (U \ X) = 0) :
    IsOpen (Y ∩ closure X) ∧ μ ((Y ∩ closure X) \ X) = 0 := by
  have hsub : ∀ x ∈ Y ∩ closure X, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ closure X := by
    intro x hx
    obtain ⟨U, hU, hxU, hnull⟩ := hloc x hx
    have hz : μ (U \ closure X) = 0 := measure_mono_null (by
      intro z hz
      exact ⟨hz.1, fun hzX => hz.2 (subset_closure hzX)⟩) hnull
    have he : U \ closure X = ∅ := (hU.sdiff isClosed_closure).eq_empty_of_measure_zero hz
    refine ⟨U, hU, hxU, ?_⟩
    intro z hz
    by_contra hn
    have : z ∈ U \ closure X := ⟨hz, hn⟩
    simp [he] at this
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, hxU, hUC⟩ := hsub x hx
    exact Filter.inter_mem (hY.mem_nhds hx.1) (Filter.mem_of_superset (hU.mem_nhds hxU) hUC)
  · apply measure_null_of_locally_null
    intro x hx
    obtain ⟨U, hU, hxU, hnull⟩ := hloc x hx.1
    refine ⟨U \ X, ?_, hnull⟩
    exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin) (by
      intro z hz
      exact ⟨hz.1, hz.2.2⟩)

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Set E} {f : E → ℂ}

/-- Glue the local holomorphic extensions and set the function equal to zero
on every missed component. The original values are preserved pointwise. -/
theorem exists_holomorphic_extension_of_local (hXY : X ⊆ Y) (hY : IsOpen Y)
    (hopen : IsOpen (Y ∩ closure X))
    (hloc : ∀ x ∈ Y ∩ closure X, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ X)) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Y ∧ EqOn F f X ∧ EqOn F 0 (Y \ (Y ∩ closure X)) := by
  classical
  choose U hU hxU g hg hgf using hloc
  let C := Y ∩ closure X
  have hagree : ∀ (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C),
      y ∈ U x hx → g y hy y = g x hx y := by
    intro x hx y hy hyU
    let W := U x hx ∩ U y hy
    have hW : IsOpen W := (hU x hx).inter (hU y hy)
    have heq : EqOn (g y hy) (g x hx) (W ∩ X) := by
      intro z hz
      exact (hgf y hy ⟨hz.1.2, hz.2⟩).trans (hgf x hx ⟨hz.1.1, hz.2⟩).symm
    have ht : W ∩ closure X ⊆ closure (W ∩ X) := hW.inter_closure
    have hext : EqOn (g y hy) (g x hx) (W ∩ closure X) :=
      heq.of_subset_closure ((hg y hy).continuousOn.mono (by intro z hz; exact hz.1.2))
        ((hg x hx).continuousOn.mono (by intro z hz; exact hz.1.1))
        (by intro z hz; exact ⟨hz.1, subset_closure hz.2⟩) ht
    exact hext ⟨⟨hyU, hxU y hy⟩, hy.2⟩
  let F : E → ℂ := fun x => if hx : x ∈ C then g x hx x else 0
  have hlocal : ∀ (x : E) (hx : x ∈ C), EqOn F (g x hx) (U x hx ∩ C) := by
    intro x hx y hy
    simp only [F, dite_eq_left hy.2]
    exact hagree x hx y hy.2 hy.1
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hxY
    by_cases hx : x ∈ C
    · have hV : IsOpen (U x hx ∩ C) := (hU x hx).inter hopen
      have hxV : x ∈ U x hx ∩ C := ⟨hxU x hx, hx⟩
      exact (((hg x hx).mono inter_subset_left).congr (hlocal x hx)).differentiableAt
        (hV.mem_nhds hxV) |>.differentiableWithinAt
    · have hxC : x ∉ closure X := fun h => hx ⟨hxY, h⟩
      have hV : IsOpen (Y \ closure X) := hY.sdiff isClosed_closure
      have hz : EqOn F (0 : E → ℂ) (Y \ closure X) := by
        intro z hz
        have hzC : z ∉ C := fun hc => hz.2 hc.2
        simp [F, hzC]
      exact ((differentiableOn_const (c := (0 : ℂ))).congr hz).differentiableAt
        (hV.mem_nhds ⟨hxY, hxC⟩) |>.differentiableWithinAt
  · intro x hxX
    have hxC : x ∈ C := ⟨hXY hxX, subset_closure hxX⟩
    exact (hlocal x hxC ⟨hxU x hxC, hxC⟩).trans (hgf x hxC ⟨hxU x hxC, hxX⟩)
  · intro x hx
    have hxC : x ∉ C := hx.2
    simp [F, hxC]

end KahlerExtension
