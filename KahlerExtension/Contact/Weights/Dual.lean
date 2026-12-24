module

public import KahlerExtension.Foundations.AffineSection.Integral
public import KahlerExtension.Foundations.AffineSection.Foot

/-!
# Integrating a directional estimate over the translates

For Lemma 6.3, keep the volume of the section as a factor and
use Fubini to integrate it. Only the additive error requires
a bounded set of relevant translates.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {N F : Set E} {A : ℝ}

/-- Integration of a bound over the translates of `P`. For a bounded set `N`, a compact set `F`
and A ≥ 0 there is a constant C with the following property for all integrable f and g ≥ 0, with f
= 0 off `N`. If on almost every translate the integral of f has absolute value at most A vol(`F`)
+ 2 plus the integral of g, where vol(`F`) is the volume of the slice of `F`, then the integral of
f over the ambient space has absolute value at most C plus the integral of g. -/
theorem integrate_section_bounds (P : Submodule ℂ E) (hN : Bornology.IsBounded N)
    (hF : IsCompact F) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : E → ℝ, Integrable f (complexVolume E) →
      Integrable g (complexVolume E) → (∀ z, 0 ≤ g z) → (∀ z ∉ N, f z = 0) →
      (∀ᵐ y ∂complexVolume ↥(Pᗮ),
        |(∫ z : P, f (sectionMap y.val P.subtypeₗᵢ z) ∂complexVolume ↥P)| ≤
          A * (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' F) + 2 +
            (∫ z : P, g (sectionMap y.val P.subtypeₗᵢ z) ∂complexVolume ↥P)) →
      |∫ x, f x ∂complexVolume E| ≤ C + ∫ x, g x ∂complexVolume E := by
  obtain ⟨Y, hY, hYout⟩ := compact_translates P hN
  let ν := complexVolume ↥(Pᗮ : Submodule ℂ E)
  let C : ℝ := A * (complexVolume E).real F + 2 * ν.real Y
  refine ⟨C, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hA measureReal_nonneg) (mul_nonneg (by norm_num) measureReal_nonneg)
  · intro f g hf hg hg0 hf0 hslice
    let Jf : (Pᗮ : Submodule ℂ E) → ℝ := fun y =>
      ∫ z : P, f (sectionMap y.val P.subtypeₗᵢ z) ∂complexVolume ↥P
    let Jg : (Pᗮ : Submodule ℂ E) → ℝ := fun y =>
      ∫ z : P, g (sectionMap y.val P.subtypeₗᵢ z) ∂complexVolume ↥P
    let JF : (Pᗮ : Submodule ℂ E) → ℝ := fun y =>
      (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' F)
    have hfam := integral_family P hf
    have hgam := integral_family P hg
    have hvol := volume_family P hF
    have hIf : Integrable Jf ν := hfam.1
    have hIg : Integrable Jg ν := hgam.1
    have hIF : Integrable JF ν := hvol.1
    have hIY : Integrable (Y.indicator (fun _ => (2 : ℝ))) ν :=
      (integrable_indicator_iff hY.measurableSet).2 (integrableOn_const hY.measure_ne_top)
    have hIbound : Integrable (fun y => A * JF y + Y.indicator (fun _ => (2 : ℝ)) y + Jg y) ν :=
      ((hIF.const_mul A).add hIY).add hIg
    have hdom : ∀ᵐ y ∂ν, ‖Jf y‖ ≤ A * JF y + Y.indicator (fun _ => (2 : ℝ)) y + Jg y := by
      filter_upwards [hslice] with y hy
      by_cases hYy : y ∈ Y
      · simpa only [Real.norm_eq_abs, indicator_of_mem hYy] using hy
      · have hzero : Jf y = 0 := by
          dsimp [Jf]
          have : (fun z : P => f (sectionMap y.val P.subtypeₗᵢ z)) = 0 := by
            funext z
            exact hf0 _ (hYout y hYy z)
          rw [this]
          simp
        have hgpos : 0 ≤ Jg y := integral_nonneg (fun z => hg0 _)
        have hFpos : 0 ≤ JF y := measureReal_nonneg
        simp only [hzero, norm_zero, indicator_of_notMem hYy, add_zero]
        exact add_nonneg (mul_nonneg hA hFpos) hgpos
    have hbound := integral_mono_ae hIf.norm hIbound hdom
    have hnorm : |∫ y, Jf y ∂ν| ≤ ∫ y, ‖Jf y‖ ∂ν := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm Jf)
    have hIYeq : (∫ y, Y.indicator (fun _ => (2 : ℝ)) y ∂ν) = 2 * ν.real Y := by
      rw [integral_indicator hY.measurableSet]
      simp [integral_const, mul_comm]
    have hbound' : (∫ y, ‖Jf y‖ ∂ν) ≤
        A * (complexVolume E).real F + 2 * ν.real Y + ∫ x, g x ∂complexVolume E := by
      calc
        _ ≤ ∫ y, (A * JF y + Y.indicator (fun _ => (2 : ℝ)) y + Jg y) ∂ν := hbound
        _ = _ := by
          have hadd1 := integral_add ((hIF.const_mul A).add hIY) hIg
          have hadd2 := integral_add (hIF.const_mul A) hIY
          simp only [Pi.add_apply] at hadd1 hadd2
          rw [hadd1, hadd2, integral_const_mul, hIYeq]
          rw [hvol.2, hgam.2]
    have hfEq : (∫ y, Jf y ∂ν) = ∫ x, f x ∂complexVolume E := hfam.2
    rw [← hfEq]
    exact hnorm.trans hbound'

end KahlerExtension
