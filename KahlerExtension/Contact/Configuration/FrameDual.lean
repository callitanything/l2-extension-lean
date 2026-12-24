module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Coordinates in a transverse frame

Lemma 5.6 requires a complex linear form on the whole ambient
space with prescribed values on two independent vectors.
-/

public section

noncomputable section

open Set

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {w u : E}

/-- If w ≠ 0 and u is not a complex multiple of w, then some continuous complex linear functional
takes the value 1 at w and 0 at u. -/
theorem frame_coordinate (hw : w ≠ 0)
    (hu : u ∉ Submodule.span ℂ ({w} : Set E)) :
    ∃ L : E →L[ℂ] ℂ, L w = 1 ∧ L u = 0 := by
  let U : Submodule ℂ E := Submodule.span ℂ ({u} : Set E)
  have hwU : w ∉ U := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have ha0 : a ≠ 0 := by
      intro hzero
      simp [hzero] at ha
      exact hw ha.symm
    apply hu
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a⁻¹, ?_⟩
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have hwq : U.mkQ w ≠ 0 := by
    intro hzero
    apply hwU
    exact (Submodule.Quotient.mk_eq_zero U).mp hzero
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hwq
  let L : E →ₗ[ℂ] ℂ := f.comp U.mkQ
  refine ⟨L.toContinuousLinearMap, ?_, ?_⟩
  · exact hf
  · change f (U.mkQ u) = 0
    have huU : u ∈ U := Submodule.mem_span_singleton_self u
    have huq : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr huU
    simp [huq]

end KahlerExtension
