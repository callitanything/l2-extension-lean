module

public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Unit diameter by dilation

Scaling preserves pseudoconvexity and compact sublevels. A diameter
bound need not equal the actual diameter in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal
open scoped Pointwise

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E} {r : ℝ}

/-- For `r > 0`, the preimage of a pseudoconvex set under the dilation `z ↦ r z` is
pseudoconvex. -/
theorem IsPseudoconvex.dilate (h : IsPseudoconvex D) (hr : 0 < r) :
    IsPseudoconvex ((fun z : E => r • z) ⁻¹' D) := by
  obtain ⟨hD, u, hu, hp, hc⟩ := h
  have hr0 : r ≠ 0 := ne_of_gt hr
  let L : E →L[ℂ] E := (r : ℂ) • ContinuousLinearMap.id ℂ E
  have hL (z : E) : L z = r • z := by simp [L, Complex.coe_smul]
  have hcont : Continuous (fun z : E => r • z) := continuous_const.smul continuous_id
  refine ⟨hD.preimage hcont, fun z => u (r • z), hu.comp hcont.continuousOn (fun _ hz => hz), ?_, ?_⟩
  · change IsPSHOn (fun z => (u (r • z) : EReal)) {z | r • z ∈ D}
    simpa [hL] using hp.affine 0 L
  · intro c
    have heq : {z ∈ (fun z : E => r • z) ⁻¹' D | u (r • z) ≤ c} =
        r⁻¹ • {z ∈ D | u z ≤ c} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr0)]
      simp
    rw [heq]
    exact (hc c).smul r⁻¹

/-- If `D` is bounded with diameter at most `r`, where `r > 0`, then the preimage of `D` under the
dilation `z ↦ r z` is bounded with diameter at most `1`. -/
theorem bounded_dilate (h : Bornology.IsBounded D) (hr : 0 < r) (hd : diam D ≤ r) :
    Bornology.IsBounded ((fun z : E => r • z) ⁻¹' D) ∧
      diam ((fun z : E => r • z) ⁻¹' D) ≤ 1 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have heq : (fun z : E => r • z) ⁻¹' D = r⁻¹ • D := by
    ext z
    simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr0)]
    simp
  rw [heq]
  refine ⟨h.smul₀ _, ?_⟩
  rw [diam_smul₀]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  rw [inv_mul_eq_div, div_le_one hr]
  exact hd

end KahlerExtension
