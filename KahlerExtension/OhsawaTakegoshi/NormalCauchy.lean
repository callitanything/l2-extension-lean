module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import KahlerExtension.Foundations.Weak.Bar

/-!
# The normal equation for a holomorphic input

This is the differential identity in (1) of Chen, arXiv:2612.27301,
used in the proof of Lemma 2.3. The operator barD includes a factor two.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {l : E →L[ℂ] ℂ} {w F G : E → ℂ}

/-- At a point where w has complex differential l, the operator `barD` (twice the antiholomorphic
derivative) sends the disc factor 1 - |w|² to -2 w conj (l v). -/
theorem barD_factor (hw : HasFDerivAt w l x) (v : E) :
    barD (fun z => (discFactor w z : ℂ)) x v = -(2 * w x * conj (l v)) := by
  have hfac : (fun z => (discFactor w z : ℂ)) = fun z => 1 - w z * conj (w z) := by
    funext z
    simp [discFactor, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hwR : HasFDerivAt w (l.restrictScalars ℝ) x := hw.restrictScalars ℝ
  have hc := Complex.conjCLE.hasFDerivAt.comp x hwR
  have hd : HasFDerivAt (fun z => 1 - w z * conj (w z))
      (0 - ((w x) • (Complex.conjCLE.toContinuousLinearMap.comp (l.restrictScalars ℝ)) +
        (conj (w x)) • (l.restrictScalars ℝ))) x := by
    convert (hasFDerivAt_const (1 : ℂ) x).sub (hwR.mul hc) using 1 <;> ext y <;> simp [mul_comm]
  rw [hfac, barD, hd.fderiv]
  simp [map_smul, smul_eq_mul]
  linear_combination ((w x * conj (l v)) - conj (w x) * l v) * Complex.I_sq

/-- If `barD G x v = 2 F(x) conj (l v)` and the disc factor a = 1 - |w|² is positive at x, then
`barD` of G / a at x is 2 (a F + w G) / a² times conj (l v). -/
theorem barD_normal_quotient (hw : HasFDerivAt w l x)
    (hpos : 0 < discFactor w x)
    (hg : DifferentiableAt ℝ G x)
    (hbar : ∀ v, barD G x v = 2 * F x * conj (l v)) (v : E) :
    barD (fun z => G z / (discFactor w z : ℂ)) x v =
      2 * (((discFactor w x : ℂ) * F x + w x * G x) / (discFactor w x : ℂ) ^ 2) *
        conj (l v) := by
  let d : E → ℂ := fun z => (discFactor w z : ℂ)
  have hd : DifferentiableAt ℝ d x := by
    have he : d = fun z => 1 - w z * conj (w z) := by
      funext z
      simp [d, discFactor, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [he]
    exact (differentiableAt_const (1 : ℂ)).sub ((hw.differentiableAt.restrictScalars ℝ).mul
      (Complex.differentiable_conj.differentiableAt.comp x (hw.differentiableAt.restrictScalars ℝ)))
  have hne : d x ≠ 0 := by
    dsimp [d]
    exact_mod_cast (ne_of_gt hpos)
  have hq : DifferentiableAt ℝ (fun z => G z / d z) x := by
    change DifferentiableAt ℝ (G * d⁻¹) x
    exact hg.mul (hd.inv hne)
  have hev : (fun z => (G z / d z) * d z) =ᶠ[𝓝 x] G := by
    filter_upwards [hd.continuousAt.eventually_ne hne] with z hz
    simp [hz]
  have hid := barD_mul hq hd v
  rw [barD_of_eventuallyEq hev, hbar v, barD_factor hw v] at hid
  dsimp [d] at hid
  have hc : (discFactor w x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  field_simp at hid ⊢
  linear_combination -hid

end KahlerExtension
