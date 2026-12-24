module

public import KahlerExtension.Foundations.AffineSection.Affine
public import KahlerExtension.Foundations.Current.Energy
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Return to the original section coordinates

Recenter the finite integral of the sum of the diagonal coefficients
and restore the volume factor of (2.2) in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : E → E →L[ℂ] E} {D : Set E}
  {R : ℝ} [FiniteDimensional ℂ E] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ}

/-- Change of the base point on an affine section. Suppose that, in coordinates centered at the
point of the section with parameter y, the sum of the diagonal coefficients has finite integral
over the part in `D` of the ball of radius 2 R. If |s - y| < R, then the trace density of the
restricted form has finite integral over the part in `D` of the ball about s of radius R in the
original coordinates. -/
theorem shift_section_mass (ν : Measure S) [ν.IsAddHaarMeasure]
    (hD : IsOpen D) (a : E) (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S)
    {s y : S} (hsy : dist s y < R)
    (hi : (∫⁻ z in ball (0 : S) (2 * R) ∩ (sectionMap (sectionMap a L y) L ⁻¹' D),
      ENNReal.ofReal (∑ j, formValue (A (sectionMap a L y + L z)) (L (b j))) ∂ν) < ⊤) :
    (∫⁻ z in ball s R ∩ (sectionMap a L ⁻¹' D),
      ENNReal.ofReal (traceDensity b (formValue ∘ sectionForm a L A) z) ∂ν) < ⊤ := by
  let Q : S → ℝ := fun z => ∑ j, formValue (A (sectionMap a L z)) (L (b j))
  let C : ℝ := 2 ^ m * ((m - 1).factorial : ℝ)
  let X : Set S := ball s R ∩ (sectionMap a L ⁻¹' D)
  let Y : Set S := ball (0 : S) (2 * R) ∩ (sectionMap (sectionMap a L y) L ⁻¹' D)
  have hXm : MeasurableSet X :=
    (isOpen_ball.inter (hD.preimage (sectionMap_isometry a L).continuous)).measurableSet
  have hYm : MeasurableSet Y :=
    (isOpen_ball.inter (hD.preimage (sectionMap_isometry (sectionMap a L y) L).continuous)).measurableSet
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htrace (z : S) : traceDensity b (formValue ∘ sectionForm a L A) z = C * Q z := by
    simp only [traceDensity, Function.comp_apply, sectionForm_apply, C, Q]
  have hshift (z : S) : Q (y + z) =
      ∑ j, formValue (A (sectionMap a L y + L z)) (L (b j)) := by
    simp [Q, sectionMap, map_add, add_assoc]
  have hsub : (fun z : S => y + z) ⁻¹' X ⊆ Y := by
    intro z hz
    have hzball : dist (y + z) s < R := hz.1
    have htri := dist_triangle (y + z) s y
    have hnorm : dist (y + z) y < 2 * R := by linarith
    refine ⟨?_, ?_⟩
    · simpa [mem_ball, dist_eq_norm] using hnorm
    · simpa [sectionMap, map_add, add_assoc] using hz.2
  have hshiftbound : (∫⁻ z in X, ENNReal.ofReal (Q z) ∂ν) ≤
      ∫⁻ z in Y, ENNReal.ofReal (Q (y + z)) ∂ν := by
    calc
      _ = ∫⁻ z, X.indicator (fun z => ENNReal.ofReal (Q z)) (y + z) ∂ν := by
        rw [lintegral_add_left_eq_self, lintegral_indicator hXm]
      _ ≤ ∫⁻ z, Y.indicator (fun z => ENNReal.ofReal (Q (y + z))) z ∂ν := by
        apply lintegral_mono
        intro z
        by_cases hz : y + z ∈ X
        · have hzY : z ∈ Y := hsub hz
          simp [hz, hzY]
        · simp [hz]
      _ = _ := lintegral_indicator hYm _
  have htarget : (∫⁻ z in X, ENNReal.ofReal (Q z) ∂ν) < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt hshiftbound
    simpa only [hshift] using hi
  change (∫⁻ z in X, ENNReal.ofReal (traceDensity b (formValue ∘ sectionForm a L A) z) ∂ν) < (∞ : ℝ≥0∞)
  simp_rw [htrace, ENNReal.ofReal_mul hC, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htarget

end KahlerExtension
