module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Gluing continuous representatives

In the regularity argument for Lemma 3.1(b) of the manuscript, local
holomorphic representatives that agree almost everywhere with the same
function agree pointwise on overlaps. Second countability controls the
exceptional set after gluing.
-/

public section

open MeasureTheory Set Filter Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SecondCountableTopology E] [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
  {B : Set E} {u : E → ℂ}

/-- If every point of `B` has an open neighborhood in `B` on which `u` agrees almost everywhere
with a holomorphic function, then `u` agrees almost everywhere on `B` with a single holomorphic
function on `B`. -/
theorem holomorphic_representative_of_local
    (hloc : ∀ x ∈ B, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ B ∧
      ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ u =ᵐ[μ.restrict U] f) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f B ∧ u =ᵐ[μ.restrict B] f := by
  classical
  choose U hU hxU hUB g hg hgu using hloc
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset ((hU x hx).mem_nhds (hxU x hx)) (hUB x hx)
  let F : E → ℂ := fun x => if hx : x ∈ B then g x hx x else u x
  have hagree : ∀ (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B),
      y ∈ U x hx → g y hy y = g x hx y := by
    intro x hx y hy hyU
    let W := U x hx ∩ U y hy
    have hW : IsOpen W := (hU x hx).inter (hU y hy)
    have h1 : u =ᵐ[μ.restrict W] g x hx := ae_mono (Measure.restrict_mono (inter_subset_left : W ⊆ U x hx) le_rfl) (hgu x hx)
    have h2 : u =ᵐ[μ.restrict W] g y hy := ae_mono (Measure.restrict_mono (inter_subset_right : W ⊆ U y hy) le_rfl) (hgu y hy)
    have heq : g y hy =ᵐ[μ.restrict W] g x hx := h2.symm.trans h1
    have hpoint := Measure.eqOn_open_of_ae_eq heq hW
      ((hg y hy).continuousOn.mono inter_subset_right)
      ((hg x hx).continuousOn.mono inter_subset_left)
    exact hpoint ⟨hyU, hxU y hy⟩
  have hlocal : ∀ (x : E) (hx : x ∈ B), EqOn F (g x hx) (U x hx) := by
    intro x hx y hy
    have hyB := hUB x hx hy
    simp only [F, dite_eq_left hyB]
    exact hagree x hx y hyB hy
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    exact ((hg x hx).congr (hlocal x hx)).differentiableAt ((hU x hx).mem_nhds (hxU x hx))
      |>.differentiableWithinAt
  · have hnull : μ (B ∩ {x | u x ≠ F x}) = 0 := by
      apply measure_null_of_locally_null
      intro x hx
      let V := U x hx.1 ∩ {z | u z ≠ F z}
      have hV : V ∈ 𝓝[B ∩ {x | u x ≠ F x}] x := by
        exact Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds ((hU x hx.1).mem_nhds (hxU x hx.1))) self_mem_nhdsWithin)
          (by intro z hz; exact ⟨hz.1, hz.2.2⟩)
      refine ⟨V, hV, ?_⟩
      have ha := ae_imp_of_ae_restrict (hgu x hx.1)
      rw [ae_iff] at ha
      apply measure_mono_null _ ha
      intro z hz hImp
      exact hz.2 ((hImp hz.1).trans (hlocal x hx.1 hz.1).symm)
    have hglobal : u =ᵐ[μ] F := by
      change ∀ᵐ x ∂μ, u x = F x
      rw [ae_iff]
      apply measure_mono_null _ hnull
      intro x hx
      have hxB : x ∈ B := by
        by_contra hn
        apply hx
        simp [F, hn]
      exact ⟨hxB, hx⟩
    exact ae_restrict_of_ae hglobal

end KahlerExtension
