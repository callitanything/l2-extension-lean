module

public import KahlerExtension.Extension.SectionTrace.MassDerivative
public import KahlerExtension.Foundations.Averages.ScalarParts

/-!
# Levi form of the mass on a translated section

Differentiate twice with respect to the translation before using
closedness in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S}
  [ν.IsAddHaarMeasure] {u : E → ℝ} {θ : S → ℝ}

/-- If θ and u are C² and θ has compact support, then the Levi form of the translated mass of u in
the direction v is the translated mass of the Levi form of u in the direction v. -/
theorem translatedMass_levi (L : S →ₗᵢ[ℂ] E) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (hu : ContDiff ℝ 2 u) (x v : E) :
    leviValue (translatedMass ν L θ u) x v =
      translatedMass ν L θ (fun y => leviValue u y v) x := by
  let d (w : E) : E → ℝ := fun z => fderiv ℝ u z w
  have hd (w : E) : ContDiff ℝ 1 (d w) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hmass : ContDiff ℝ 2 (translatedMass ν L θ u) := translatedMass_contDiff_two L hθ hc hu
  have hsecond (w : E) (z : E) : fderiv ℝ (d w) z w = secondReal u z w := by
    have hud : DifferentiableAt ℝ (fderiv ℝ u) z :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
    dsimp [d, secondReal]
    rw [fderiv_clm_apply hud (differentiableAt_const w)]
    simp
  have hsec (w : E) : secondReal (translatedMass ν L θ u) x w =
      translatedMass ν L θ (fun z => secondReal u z w) x := by
    have hmd : DifferentiableAt ℝ (fderiv ℝ (translatedMass ν L θ u)) x :=
      ((hmass.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    have he : (fun z => fderiv ℝ (translatedMass ν L θ u) z w) = translatedMass ν L θ (d w) := by
      funext z
      exact translatedMass_deriv L hθ.continuous hc (hu.of_le (by norm_num)) z w
    have he' : secondReal (translatedMass ν L θ u) x w =
        fderiv ℝ (fun z => fderiv ℝ (translatedMass ν L θ u) z w) x w := by
      dsimp [secondReal]
      rw [fderiv_clm_apply hmd (differentiableAt_const w)]
      simp
    rw [he', he, translatedMass_deriv L hθ.continuous hc (hd w) x w]
    simp only [hsecond]
  have hi (w : E) : Integrable (fun z => θ z * secondReal u (x + L z) w) ν := by
    have hcont : Continuous (fun z => secondReal u (x + L z) w) := by
      have hsec : Continuous (fun z => secondReal u z w) := by
        dsimp [secondReal]
        exact (((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
          continuous_const).clm_apply continuous_const
      exact hsec.comp (continuous_const.add L.continuous)
    exact (hθ.continuous.mul hcont).integrable_of_hasCompactSupport hc.mul_right
  rw [leviValue, hsec v, hsec (Complex.I • v)]
  unfold translatedMass
  have he : (fun z => θ z * leviValue u (x + L z) v) = fun z =>
      (θ z * secondReal u (x + L z) v + θ z * secondReal u (x + L z) (Complex.I • v)) / 4 := by
    funext z
    simp only [leviValue]
    ring
  rw [he, integral_div, integral_add (hi v) (hi (Complex.I • v))]

end KahlerExtension
