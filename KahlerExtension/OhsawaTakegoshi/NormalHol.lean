module

public import KahlerExtension.Foundations.Weak.Strong
public import KahlerExtension.OhsawaTakegoshi.PowerMass

/-!
# Holomorphic corrections to normal equations

For the regular hyperplane problem in Lemma 2.3 we subtract
solutions with the same antiholomorphic differential.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {l : E →L[ℂ] ℂ}
  {w F G : E → ℂ}

/-- If F and G are real differentiable at x with the same `barD` in every direction, then F - G
is complex differentiable at x. -/
theorem hol_sub_of_barD_eq (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (he : ∀ v, barD F x v = barD G x v) :
    DifferentiableAt ℂ (fun z => F z - G z) x := by
  apply differentiableAt_of_barD_eq_zero (hF.sub hG)
  intro v
  have hh := he v
  simp [barD, fderiv_sub hF hG] at hh ⊢
  linear_combination hh

/-- If F is complex differentiable at x and `barD G x v = 2 F(x) conj (l v)`, where l is the
complex derivative of w at x, then w̄ F - G is complex differentiable at x. -/
theorem hol_conj_sub (hw : HasFDerivAt w l x) (hF : DifferentiableAt ℂ F x)
    (hg : DifferentiableAt ℝ G x) (hbar : ∀ v, barD G x v = 2 * F x * conj (l v)) :
    DifferentiableAt ℂ (fun z => conj (w z) * F z - G z) x := by
  have hwR := hw.differentiableAt.restrictScalars ℝ
  have hc : DifferentiableAt ℝ (fun z => conj (w z)) x :=
    Complex.differentiable_conj.differentiableAt.comp x hwR
  apply hol_sub_of_barD_eq (hc.mul (hF.restrictScalars ℝ)) hg
  intro v
  change barD (fun z => conj (w z) * F z) x v = barD G x v
  rw [barD_mul hc (hF.restrictScalars ℝ), barD_eq_zero hF, mul_zero, add_zero, hbar v]
  have hd := (Complex.conjCLE.hasFDerivAt.comp x (hw.restrictScalars ℝ)).fderiv
  change fderiv ℝ (fun z => conj (w z)) x = _ at hd
  simp [barD, hd, map_smul, smul_eq_mul]
  linear_combination (-F x * conj (l v)) * Complex.I_sq

/-- If F is complex differentiable at x and the disc factor is positive there, then
F / (1 - |w|²)² has vanishing `barD` at x in every direction v with l v = 0. -/
theorem barD_tangent_div (hw : HasFDerivAt w l x)
    (hpos : 0 < discFactor w x) (hF : DifferentiableAt ℂ F x)
    (v : E) (hv : l v = 0) :
    barD (fun z => F z / (discFactor w z : ℂ) ^ 2) x v = 0 := by
  let d : E → ℂ := fun z => (discFactor w z : ℂ)
  have he : d = fun z => 1 - w z * conj (w z) := by
    funext z
    simp [d, discFactor, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hwR := hw.restrictScalars ℝ
  have hc := Complex.conjCLE.hasFDerivAt.comp x hwR
  have hd : HasFDerivAt d
      (0 - ((w x) • (Complex.conjCLE.toContinuousLinearMap.comp (l.restrictScalars ℝ)) +
        (conj (w x)) • (l.restrictScalars ℝ))) x := by
    rw [he]
    convert (hasFDerivAt_const (1 : ℂ) x).sub (hwR.mul hc) using 1 <;> ext y <;> simp [mul_comm]
  have hbarD : barD d x v = 0 := by
    rw [barD, hd.fderiv]
    simp [map_smul, smul_eq_mul, hv]
  have hbarD2 : barD (fun z => d z ^ 2) x v = 0 := by
    have hh := barD_mul hd.differentiableAt hd.differentiableAt v
    simpa [pow_two, hbarD] using hh
  have hd2 : DifferentiableAt ℝ (fun z => d z ^ 2) x := by
    convert hd.differentiableAt.mul hd.differentiableAt using 1; ext z; simp [pow_two]
  have hne : d x ≠ 0 := by
    dsimp [d]
    exact_mod_cast (ne_of_gt hpos)
  have hq : DifferentiableAt ℝ (fun z => F z / d z ^ 2) x := by
    change DifferentiableAt ℝ (F * (fun z => d z ^ 2)⁻¹) x
    exact (hF.restrictScalars ℝ).mul (hd2.inv (pow_ne_zero 2 hne))
  have hev : (fun z => (F z / d z ^ 2) * d z ^ 2) =ᶠ[𝓝 x] F := by
    filter_upwards [hd.differentiableAt.continuousAt.eventually_ne hne] with z hz
    simp [hz]
  have hh := barD_mul hq hd2 v
  rw [barD_of_eventuallyEq hev, barD_eq_zero hF, hbarD2] at hh
  change barD (fun z => F z / d z ^ 2) x v = 0
  exact (mul_eq_zero.mp (by simpa using hh.symm)).resolve_right (pow_ne_zero 2 hne)

end KahlerExtension
