module

public import KahlerExtension.Foundations.Levi.LeviOperator
public import KahlerExtension.Foundations.Plane.Square
public import KahlerExtension.Foundations.Weak.Phase

/-!
# The rank one estimate for a cutoff

A squared complex differential bounded by the metric gives the
same order bound after multiplication by a positive Levi form
in Proposition 4.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {c : ℝ}
  {u : E → ℝ}

/-- At a point z let u have nonnegative Levi form, represented by the operator B, and let l be a
real covector whose complex-linear part satisfies |∂l(v)|² ≤ c `formValue A v` for all v. Then
the energy `planeEnergy` of l with B on the frame a, b is at most c times the mixed density
`planeLevi` of A and u. -/
theorem planeEnergy_le_metric {z : E}
    (hl : ∀ v, 0 ≤ leviValue u z v)
    (A B : E →L[ℂ] E) (hB : ∀ v, formValue B v = leviValue u z v)
    (l : E →L[ℝ] ℝ) (a b : E)
    (hd : ∀ v, Complex.normSq (dzPart l v) ≤ c * formValue A v) :
    planeEnergy B a b l l ≤ c * planeLevi A a b u z := by
  obtain ⟨L, hL⟩ := exists_levi_operator E
  let G : E →L[ℝ] E →L[ℝ] ℝ := l.smulRight l
  let R := L G
  have hR (v : E) : formValue R v = Complex.normSq (dzPart l v) := by
    rw [normSq_dzPart]
    have h := hL G v v
    have hs : (inner ℂ v (R v)).re = (inner ℂ (R v) v).re := by
      change RCLike.re (inner ℂ v (R v)) = RCLike.re (inner ℂ (R v) v)
      exact inner_re_symm _ _
    rw [formValue, hs, h]
    simp [G, pow_two]
  have htwo (v w : E) : realTwoForm R v w =
      (l w * l (Complex.I • v) - l v * l (Complex.I • w)) / 2 := by
    have hv := hL G v (Complex.I • w)
    have hw := hL G w (Complex.I • v)
    have hv' : (inner ℂ w (R v)).im =
        (l v * l (Complex.I • w) - l (Complex.I • v) * l w) / 4 := by
      simp [G, inner_smul_right, Complex.mul_re, smul_smul] at hv
      have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (R v) w)
      simp only [Complex.conj_im] at hi
      linarith
    have hw' : (inner ℂ v (R w)).im =
        (l w * l (Complex.I • v) - l (Complex.I • w) * l v) / 4 := by
      simp [G, inner_smul_right, Complex.mul_re, smul_smul] at hw
      have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (R w) v)
      simp only [Complex.conj_im] at hi
      linarith
    change (inner ℂ v (R w)).im - (inner ℂ w (R v)).im = _
    rw [hw', hv']
    ring
  let H := fderiv ℝ (fderiv ℝ u) z
  have hH : ∀ v, 0 ≤ H v v + H (Complex.I • v) (Complex.I • v) := by
    intro v
    have := hl v
    dsimp [leviValue, secondReal, H] at this ⊢
    linarith
  have hpos : ∀ v, 0 ≤ formValue ((c : ℂ) • A - R) v := by
    intro v
    have hh := hd v
    rw [← hR] at hh
    simp only [formValue, sub_apply, smul_apply,
      inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at ⊢ hh
    linarith
  have hcontract := planeHessian_nonneg ((c : ℂ) • A - R) a b H hpos hH
  have hid : planeHessian R a b H = 2 * leviValue u z (planeVector a b l) := by
    unfold planeHessian cyclicValue leviValue secondReal planeVector
    simp only [ContinuousLinearMap.flip_apply, htwo]
    change _ = 2 * ((H (planeVector a b l) (planeVector a b l) +
      H (Complex.I • planeVector a b l) (Complex.I • planeVector a b l)) / 4)
    simp [planeVector, smul_add, smul_sub, map_add, map_sub, map_smul, smul_comm Complex.I (_ : ℝ), smul_smul]
    ring
  have hlinear : planeHessian ((c : ℂ) • A - R) a b H =
      c * planeHessian A a b H - planeHessian R a b H := by
    simp only [planeHessian, cyclicValue, realTwoForm, ContinuousLinearMap.flip_apply,
      sub_apply, smul_apply, inner_sub_right,
      inner_smul_right, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hlinear, hid] at hcontract
  rw [planeEnergy_self, hB]
  change 2 * leviValue u z (planeVector a b l) ≤ c * planeHessian A a b H
  linarith

end KahlerExtension
