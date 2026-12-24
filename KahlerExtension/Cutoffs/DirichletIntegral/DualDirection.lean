module

public import KahlerExtension.Foundations.AffineSection.Volume
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Directional bounds and real linear combinations

The bound replaces the finite Dirichlet integral (3.6) in the hypotheses
of Lemma 3.4(b). A uniform additive constant suffices. The set of controlled
directions is a real vector space, which gives all directions in Lemma 6.3.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {u : E → ℝ} {v : E}

/-- Directional test estimate uniform under differentiable scalar
contractions. Including integrability permits addition of directions. -/
def HasDualBound (D : Set E) (u : E → ℝ) (v : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → (∀ x, |deriv φ x| ≤ 1) →
      ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ D →
        Integrable (fun z => φ (u z) * fderiv ℝ g z v) (complexVolume E) ∧
          |∫ z, φ (u z) * fderiv ℝ g z v ∂complexVolume E| ≤
          C * (1 + ∫ z, g z ^ 2 ∂complexVolume E)

/-- Dual bounds in the directions v and w give a dual bound in the direction v + w. -/
theorem HasDualBound.add {w : E} (h : HasDualBound D u v) (hw : HasDualBound D u w) :
    HasDualBound D u (v + w) := by
  obtain ⟨C₁, hC₁, h₁⟩ := h
  obtain ⟨C₂, hC₂, h₂⟩ := hw
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro φ hφ hφd g hg hgc hgs
  obtain ⟨hi₁, hb₁⟩ := h₁ φ hφ hφd g hg hgc hgs
  obtain ⟨hi₂, hb₂⟩ := h₂ φ hφ hφd g hg hgc hgs
  have heq : (fun z => φ (u z) * fderiv ℝ g z (v + w)) =
      (fun z => φ (u z) * fderiv ℝ g z v) + (fun z => φ (u z) * fderiv ℝ g z w) := by
    funext z
    simp [map_add, mul_add]
  rw [heq]
  refine ⟨hi₁.add hi₂, ?_⟩
  rw [integral_add' hi₁ hi₂]
  calc
    _ ≤ |∫ z, φ (u z) * fderiv ℝ g z v ∂complexVolume E| +
        |∫ z, φ (u z) * fderiv ℝ g z w ∂complexVolume E| := abs_add_le _ _
    _ ≤ C₁ * (1 + ∫ z, g z ^ 2 ∂complexVolume E) +
        C₂ * (1 + ∫ z, g z ^ 2 ∂complexVolume E) := add_le_add hb₁ hb₂
    _ = _ := by ring

/-- A dual bound in the direction v gives one in the direction r v for every real r. -/
theorem HasDualBound.smul (h : HasDualBound D u v) (r : ℝ) :
    HasDualBound D u (r • v) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨|r| * C, mul_nonneg (abs_nonneg r) hC, ?_⟩
  intro φ hφ hφd g hg hgc hgs
  obtain ⟨hi, hb⟩ := hbound φ hφ hφd g hg hgc hgs
  have heq : (fun z => φ (u z) * fderiv ℝ g z (r • v)) =
      fun z => r * (φ (u z) * fderiv ℝ g z v) := by
    funext z
    simp [map_smul, smul_eq_mul]
    ring
  rw [heq]
  refine ⟨hi.const_mul r, ?_⟩
  rw [integral_const_mul, abs_mul]
  calc
    _ ≤ |r| * (C * (1 + ∫ z, g z ^ 2 ∂complexVolume E)) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg r)
    _ = _ := by ring

end KahlerExtension
