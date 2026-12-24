module

public import KahlerExtension.Examples.PathMetric
public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The punctured unit ball as an instance of the hypotheses

In every finite dimension at least one the unit ball without its center carries a complete Kähler
form that depends only on s = |z|². It belongs to the potential u(s) = -log (1 - s) -
log (1 - log s), and its Levi operator is u'(s) v + u''(s) ⟨z, v⟩ z. The first summand of u makes
the sphere infinitely distant and the second one the center. Completeness follows from
`IsBoundedCompleteKahlerDomain.of_exhaustion` with the exhaustion
-log (1 - |z|²) + log (1 - log |z|²).

In ℂ² the punctured ball is not pseudoconvex (`not_isPseudoconvex_puncturedBall`). It is therefore
an instance of the hypotheses of Theorems 1.1 and 1.2 in the case of a domain that is not
pseudoconvex.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## Forms with radial coefficients -/

/-- The operator field that sends v to a(|z|²) v + b(|z|²) ⟨z, v⟩ z. For a = u' and b = u'' this is
the Levi operator of the function u(|z|²). -/
def radialForm (a b : ℝ → ℝ) (z : E) : E →L[ℂ] E :=
  a (‖z‖ ^ 2) • ContinuousLinearMap.id ℂ E + b (‖z‖ ^ 2) • (innerSL ℂ z).smulRight z

/-- The value of the operator field at z on a vector v, written out. -/
theorem radialForm_apply (a b : ℝ → ℝ) (z v : E) :
    radialForm a b z v =
      (a (‖z‖ ^ 2) : ℂ) • v + ((b (‖z‖ ^ 2) : ℝ) : ℂ) • (inner ℂ z v • z) := by
  simp [radialForm, ← Complex.coe_smul]

/-- The quadratic form of the field is a(|z|²) |v|² + b(|z|²) |⟨z, v⟩|². -/
theorem formValue_radialForm (a b : ℝ → ℝ) (z v : E) :
    formValue (radialForm a b z) v =
      a (‖z‖ ^ 2) * ‖v‖ ^ 2 + b (‖z‖ ^ 2) * ‖inner ℂ z v‖ ^ 2 := by
  have h : inner ℂ v (radialForm a b z v) =
      ((a (‖z‖ ^ 2) * ‖v‖ ^ 2 + b (‖z‖ ^ 2) * ‖inner ℂ z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [radialForm_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm v z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [formValue, h, Complex.ofReal_re]

/-- The operator field is smooth on D if the coefficients are smooth at |z|² for all z in D. -/
theorem radialForm_contDiffOn {a b : ℝ → ℝ} {D : Set E}
    (ha : ∀ z ∈ D, ContDiffAt ℝ ∞ a (‖z‖ ^ 2)) (hb : ∀ z ∈ D, ContDiffAt ℝ ∞ b (‖z‖ ^ 2)) :
    ContDiffOn ℝ ∞ (radialForm (E := E) a b) D := by
  have hB : IsBoundedBilinearMap ℝ (fun p : E × E => (innerSL ℂ p.1).smulRight p.2) :=
    { add_left := by intro x y z; ext v; simp [add_smul]
      smul_left := by
        intro c x y; ext v
        simp [← Complex.coe_smul, mul_smul]
      add_right := by intro x y z; ext v; simp
      smul_right := by
        intro c x y; ext v
        simp [← Complex.coe_smul, smul_smul, mul_comm]
      bound := ⟨1, one_pos, fun x y => by simp [ContinuousLinearMap.norm_smulRight_apply]⟩ }
  have hn : ContDiff ℝ ∞ (fun z : E => ‖z‖ ^ 2) := contDiff_norm_sq ℂ
  have h : ContDiff ℝ ∞ (fun z : E => (innerSL ℂ z).smulRight z) :=
    hB.contDiff.comp (contDiff_id.prodMk contDiff_id)
  intro z hz
  have ha' : ContDiffAt ℝ ∞ (fun z : E => a (‖z‖ ^ 2)) z := (ha z hz).comp z hn.contDiffAt
  have hb' : ContDiffAt ℝ ∞ (fun z : E => b (‖z‖ ^ 2)) z := (hb z hz).comp z hn.contDiffAt
  exact ((ha'.smul contDiffAt_const).add (hb'.smul h.contDiffAt)).contDiffWithinAt

omit [InnerProductSpace ℂ E] in
private theorem hasDerivAt_line [NormedSpace ℝ E] (x p : E) :
    HasDerivAt (fun t : ℝ => x + t • p) p 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x

private theorem hasDerivAt_norm_sq_line (x p : E) :
    HasDerivAt (fun t : ℝ => ‖x + t • p‖ ^ 2) (2 * (inner ℂ x p).re) 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have h : HasDerivAt (fun t : ℝ => ‖x + t • p‖ ^ 2) (2 * inner ℝ (x + (0 : ℝ) • p) p) 0 :=
    (hasDerivAt_line x p).norm_sq
  rw [zero_smul, add_zero] at h
  exact h

/-- The derivative at t = 0 of the coefficient `realTwoForm` of the field at x + t p on the
constant vectors v and w, if a' = b and b' = c at |x|². -/
private theorem radialForm_hasDerivAt_line {a b : ℝ → ℝ} {c : ℝ} {x : E}
    (ha : HasDerivAt a (b (‖x‖ ^ 2)) (‖x‖ ^ 2)) (hb : HasDerivAt b c (‖x‖ ^ 2)) (p v w : E) :
    HasDerivAt (fun t : ℝ => realTwoForm (radialForm a b (x + t • p)) v w)
      (b (‖x‖ ^ 2) * (2 * (inner ℂ x p).re) * ((inner ℂ v w).im - (inner ℂ w v).im) +
        c * (2 * (inner ℂ x p).re) *
          ((inner ℂ x w * inner ℂ v x).im - (inner ℂ x v * inner ℂ w x).im) +
        b (‖x‖ ^ 2) * ((inner ℂ p w * inner ℂ v x + inner ℂ x w * inner ℂ v p).im -
          (inner ℂ p v * inner ℂ w x + inner ℂ x v * inner ℂ w p).im)) 0 := by
  have hl := hasDerivAt_line x p
  have hs := hasDerivAt_norm_sq_line x p
  have hsa : HasDerivAt (fun t : ℝ => a (‖x + t • p‖ ^ 2))
      (b (‖x‖ ^ 2) * (2 * (inner ℂ x p).re)) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := a) (by simpa using ha) hs
  have hsb : HasDerivAt (fun t : ℝ => b (‖x + t • p‖ ^ 2)) (c * (2 * (inner ℂ x p).re)) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := b) (by simpa using hb) hs
  have hL (q : E) : HasDerivAt (fun t : ℝ => inner ℂ (x + t • p) q) (inner ℂ p q) 0 := by
    simpa using hl.inner ℂ (hasDerivAt_const (0 : ℝ) q)
  have hR (q : E) : HasDerivAt (fun t : ℝ => inner ℂ q (x + t • p)) (inner ℂ q p) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).inner ℂ hl
  have him {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) : HasDerivAt (fun t => (f t).im) f'.im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)
  have e : (fun t : ℝ => realTwoForm (radialForm a b (x + t • p)) v w) = fun t =>
      a (‖x + t • p‖ ^ 2) * ((inner ℂ v w).im - (inner ℂ w v).im) +
        b (‖x + t • p‖ ^ 2) *
        ((inner ℂ (x + t • p) w * inner ℂ v (x + t • p)).im -
          (inner ℂ (x + t • p) v * inner ℂ w (x + t • p)).im) := by
    funext t
    simp only [realTwoForm, radialForm_apply, inner_add_right, inner_smul_right,
      Complex.add_im, Complex.im_ofReal_mul]
    ring
  rw [e]
  have h := (hsa.mul_const ((inner ℂ v w).im - (inner ℂ w v).im)).add (hsb.mul
    ((him ((hL w).mul (hR v))).sub (him ((hL v).mul (hR w)))))
  convert h using 1
  simp
  ring

/-- The form of a smooth field with radial coefficients a and b is closed if a' = b. -/
theorem isClassicallyClosed_radialForm {a b : ℝ → ℝ} {D : Set E} (hD : IsOpen D)
    (hsm : ContDiffOn ℝ ∞ (radialForm (E := E) a b) D)
    (ha : ∀ z ∈ D, HasDerivAt a (b (‖z‖ ^ 2)) (‖z‖ ^ 2))
    (hb : ∀ z ∈ D, DifferentiableAt ℝ b (‖z‖ ^ 2)) :
    IsClassicallyClosed D (radialForm (E := E) a b) := by
  have key : ∀ x ∈ D, ∀ p v w : E,
      fderiv ℝ (fun z => realTwoForm (radialForm a b z) v w) x p =
      deriv (fun t : ℝ => realTwoForm (radialForm a b (x + t • p)) v w) 0 := by
    intro x hx p v w
    have hd : DifferentiableAt ℝ (fun z => realTwoForm (radialForm a b z) v w) x :=
      ((realTwoForm_contDiffOn (hsm.of_le (by simp)) v w).contDiffAt
        (hD.mem_nhds hx)).differentiableAt (by norm_num)
    have hd' : HasFDerivAt (fun z => realTwoForm (radialForm a b z) v w)
        (fderiv ℝ (fun z => realTwoForm (radialForm a b z) v w) x) (x + (0 : ℝ) • p) := by
      simpa using hd.hasFDerivAt
    exact (hd'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x p)).deriv.symm
  intro x hx v w t
  have hL := fun p v w => (radialForm_hasDerivAt_line (ha x hx) (hb x hx).hasDerivAt p v w).deriv
  rw [key x hx, key x hx, key x hx, hL, hL, hL]
  simp only [Complex.add_im, Complex.mul_im, ← inner_conj_symm t v, ← inner_conj_symm t w,
    ← inner_conj_symm w v, ← inner_conj_symm v x, ← inner_conj_symm w x, ← inner_conj_symm t x,
    Complex.conj_re, Complex.conj_im]
  ring

/-! ## The form on the punctured ball -/

/-- The first derivative 1 / (1 - s) + 1 / (s (1 - log s)) of
u(s) = -log (1 - s) - log (1 - log s). -/
def puncturedBallCoeff (s : ℝ) : ℝ := (1 - s)⁻¹ + (s * (1 - Real.log s))⁻¹

/-- The second derivative 1 / (1 - s)² + log s / (s (1 - log s))² of
u(s) = -log (1 - s) - log (1 - log s). -/
def puncturedBallCoeffDeriv (s : ℝ) : ℝ :=
  (1 - s)⁻¹ ^ 2 + Real.log s * (s * (1 - Real.log s))⁻¹ ^ 2

/-- The Levi operator of -log (1 - |z|²) - log (1 - log |z|²), which sends v to
u'(|z|²) v + u''(|z|²) ⟨z, v⟩ z with u' = `puncturedBallCoeff` and
u'' = `puncturedBallCoeffDeriv`. -/
def puncturedBallForm : E → E →L[ℂ] E := radialForm puncturedBallCoeff puncturedBallCoeffDeriv

private theorem mul_one_sub_log_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    0 < s * (1 - Real.log s) :=
  mul_pos h0 (by linarith [Real.log_neg h0 h1])

private theorem contDiffAt_puncturedBallCoeff {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ContDiffAt ℝ ∞ puncturedBallCoeff s ∧ ContDiffAt ℝ ∞ puncturedBallCoeffDeriv s := by
  have hl : ContDiffAt ℝ ∞ Real.log s := Real.contDiffAt_log.mpr h0.ne'
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - s)⁻¹) s :=
    (contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr h1).ne'
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => (s * (1 - Real.log s))⁻¹) s :=
    (contDiffAt_id.mul (contDiffAt_const.sub hl)).inv (mul_one_sub_log_pos h0 h1).ne'
  exact ⟨h2.add h3, (h2.pow 2).add (hl.mul (h3.pow 2))⟩

/-- On (0, 1) the function `puncturedBallCoeffDeriv` is the derivative of `puncturedBallCoeff`. -/
theorem hasDerivAt_puncturedBallCoeff {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt puncturedBallCoeff (puncturedBallCoeffDeriv s) s := by
  have h2 := (mul_one_sub_log_pos h0 h1).ne'
  have h3 : 1 - s ≠ 0 := by linarith
  have h4 : 1 - Real.log s ≠ 0 := by linarith [Real.log_neg h0 h1]
  have d1 := ((hasDerivAt_id s).const_sub 1).inv h3
  have d2 := ((hasDerivAt_id s).mul ((Real.hasDerivAt_log h0.ne').const_sub 1)).inv h2
  refine (d1.add d2).congr_deriv ?_
  simp only [puncturedBallCoeffDeriv, id, Pi.mul_apply]
  field_simp
  ring

omit [InnerProductSpace ℂ E] in
private theorem norm_sq_mem_Ioo {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) :
    0 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 1 := by
  have h1 : ‖z‖ < 1 := by simpa using hz.1
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  exact ⟨by positivity, by nlinarith⟩

/-- On the punctured ball the quadratic form is at least
|v|² + (|⟨z, v⟩| / (1 - |z|²))² + (|⟨z, v⟩| / (|z|² (1 - log |z|²)))². -/
theorem le_formValue_puncturedBallForm {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) (v : E) :
    ‖v‖ ^ 2 + ((1 - ‖z‖ ^ 2)⁻¹ * ‖inner ℂ z v‖) ^ 2 +
      ((‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹ * ‖inner ℂ z v‖) ^ 2 ≤
      formValue (puncturedBallForm z) v := by
  obtain ⟨h0, h1⟩ := norm_sq_mem_Ioo hz
  rw [puncturedBallForm, formValue_radialForm]
  have hc : ‖inner ℂ z v‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; gcongr; exact norm_inner_le_norm z v
  set s := ‖z‖ ^ 2
  set c := ‖inner ℂ z v‖
  have hd := mul_one_sub_log_pos h0 h1
  have hl := Real.log_neg h0 h1
  set l := Real.log s with hldef
  set r := (s * (1 - l))⁻¹ with hr
  have hrr : r * (s * (1 - l)) = 1 := inv_mul_cancel₀ hd.ne'
  have hi : 1 ≤ (1 - s)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have e : puncturedBallCoeff s * ‖v‖ ^ 2 + puncturedBallCoeffDeriv s * c ^ 2 =
      (1 - s)⁻¹ * ‖v‖ ^ 2 + ((1 - s)⁻¹ * c) ^ 2 + (r * ‖v‖ ^ 2 + l * r ^ 2 * c ^ 2) := by
    simp only [puncturedBallCoeff, puncturedBallCoeffDeriv, ← hldef, ← hr]; ring
  rw [e]
  have h2 : (r * c) ^ 2 ≤ r * ‖v‖ ^ 2 + l * r ^ 2 * c ^ 2 := by
    have h3 : r ^ 2 * (1 - l) * c ^ 2 ≤ r ^ 2 * (1 - l) * (s * ‖v‖ ^ 2) := by
      have : 0 ≤ 1 - l := by linarith
      gcongr
    have h4 : r ^ 2 * (1 - l) * (s * ‖v‖ ^ 2) = r * ‖v‖ ^ 2 := by
      calc _ = r * (r * (s * (1 - l))) * ‖v‖ ^ 2 := by ring
        _ = _ := by rw [hrr, mul_one]
    nlinarith
  nlinarith [sq_nonneg ‖v‖]

/-- On the punctured ball the speed of v is at least |v|, |⟨z, v⟩| / (1 - |z|²) and
|⟨z, v⟩| / (|z|² (1 - log |z|²)). -/
private theorem le_puncturedBallSpeed {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) (v : E) :
    ‖v‖ ≤ Real.sqrt (2 * formValue (puncturedBallForm z) v) ∧
      (1 - ‖z‖ ^ 2)⁻¹ * ‖inner ℂ z v‖ ≤ Real.sqrt (2 * formValue (puncturedBallForm z) v) ∧
      (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹ * ‖inner ℂ z v‖ ≤
        Real.sqrt (2 * formValue (puncturedBallForm z) v) := by
  have h := le_formValue_puncturedBallForm hz v
  set p := (1 - ‖z‖ ^ 2)⁻¹ * ‖inner ℂ z v‖
  set q := (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹ * ‖inner ℂ z v‖
  refine ⟨?_, ?_, ?_⟩ <;> apply Real.le_sqrt_of_sq_le <;>
    nlinarith [sq_nonneg ‖v‖, sq_nonneg p, sq_nonneg q]

/-- On the punctured ball the operator field is smooth, positive definite and closed. -/
theorem isKahlerForm_puncturedBallForm :
    IsKahlerForm (ball (0 : E) 1 \ {0}) puncturedBallForm := by
  have hsm : ContDiffOn ℝ ∞ (puncturedBallForm (E := E)) (ball (0 : E) 1 \ {0}) :=
    radialForm_contDiffOn
      (fun z hz => (contDiffAt_puncturedBallCoeff (norm_sq_mem_Ioo hz).1 (norm_sq_mem_Ioo hz).2).1)
      (fun z hz => (contDiffAt_puncturedBallCoeff (norm_sq_mem_Ioo hz).1 (norm_sq_mem_Ioo hz).2).2)
  refine ⟨hsm, fun z hz v hv => ?_, isClassicallyClosed_radialForm
    (isOpen_ball.sdiff isClosed_singleton) hsm
    (fun z hz => hasDerivAt_puncturedBallCoeff (norm_sq_mem_Ioo hz).1 (norm_sq_mem_Ioo hz).2)
    (fun z hz => (contDiffAt_puncturedBallCoeff (norm_sq_mem_Ioo hz).1
      (norm_sq_mem_Ioo hz).2).2.differentiableAt (by simp))⟩
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact lt_of_lt_of_le (by positivity) (le_formValue_puncturedBallForm hz v)

/-! ## Completeness -/

/-- The function -log (1 - |z|²) + log (1 - log |z|²), which tends to infinity at the sphere and at
the center of the ball. -/
def puncturedBallExhaustion (z : E) : ℝ :=
  -Real.log (1 - ‖z‖ ^ 2) + Real.log (1 - Real.log (‖z‖ ^ 2))

/-- The exhaustion is of class C¹ on the punctured ball, and its derivative in the direction v is
(1 / (1 - |z|²) - 1 / (|z|² (1 - log |z|²))) 2 Re ⟨z, v⟩. -/
private theorem puncturedBallExhaustion_fderiv {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) :
    ContDiffAt ℝ 1 (puncturedBallExhaustion (E := E)) z ∧
      ∀ v, fderiv ℝ (puncturedBallExhaustion (E := E)) z v =
        ((1 - ‖z‖ ^ 2)⁻¹ - (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹) * (2 * (inner ℂ z v).re) := by
  obtain ⟨h0, h1⟩ := norm_sq_mem_Ioo hz
  have h2 : 1 - ‖z‖ ^ 2 ≠ 0 := by linarith
  have h3 : 1 - Real.log (‖z‖ ^ 2) ≠ 0 := by linarith [Real.log_neg h0 h1]
  let f : ℝ → ℝ := fun s => -Real.log (1 - s) + Real.log (1 - Real.log s)
  have hf : ContDiffAt ℝ 1 f (‖z‖ ^ 2) :=
    ((contDiffAt_const.sub contDiffAt_id).log h2).neg.add
      ((contDiffAt_const.sub (Real.contDiffAt_log.mpr h0.ne')).log h3)
  have hf' : HasDerivAt f ((1 - ‖z‖ ^ 2)⁻¹ - (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹)
      (‖z‖ ^ 2) := by
    have d1 := (((hasDerivAt_id (‖z‖ ^ 2)).const_sub 1).log h2).neg
    have d2 := ((Real.hasDerivAt_log h0.ne').const_sub 1).log h3
    refine (d1.add d2).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hn : ContDiff ℝ 1 (fun z : E => ‖z‖ ^ 2) := contDiff_norm_sq ℂ
  have hc : ContDiffAt ℝ 1 (puncturedBallExhaustion (E := E)) z :=
    ContDiffAt.comp (g := f) (f := fun z : E => ‖z‖ ^ 2) z hf hn.contDiffAt
  refine ⟨hc, fun v => ?_⟩
  have h4 : HasDerivAt (fun t : ℝ => puncturedBallExhaustion (z + t • v)) _ 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := f) (by rw [zero_smul, add_zero]; exact hf')
      (hasDerivAt_norm_sq_line z v)
  have h5 : HasFDerivAt (puncturedBallExhaustion (E := E))
      (fderiv ℝ (puncturedBallExhaustion (E := E)) z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  have h6 : HasDerivAt (fun t : ℝ => puncturedBallExhaustion (z + t • v))
      (fderiv ℝ (puncturedBallExhaustion (E := E)) z v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := puncturedBallExhaustion) (f := fun t : ℝ => z + t • v)
      (0 : ℝ) h5 (hasDerivAt_line z v)
  exact h6.unique h4

/-- On the punctured ball the derivative of the exhaustion is at most four times the speed. -/
private theorem abs_fderiv_puncturedBallExhaustion_le {z : E} (hz : z ∈ ball (0 : E) 1 \ {0})
    (v : E) : |fderiv ℝ (puncturedBallExhaustion (E := E)) z v| ≤
      4 * Real.sqrt (2 * formValue (puncturedBallForm z) v) := by
  obtain ⟨h0, h1⟩ := norm_sq_mem_Ioo hz
  obtain ⟨-, h2, h3⟩ := le_puncturedBallSpeed hz v
  rw [(puncturedBallExhaustion_fderiv hz).2]
  have hp : 0 < (1 - ‖z‖ ^ 2)⁻¹ := inv_pos.mpr (by linarith)
  have hq : 0 < (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹ := inv_pos.mpr (mul_one_sub_log_pos h0 h1)
  set p := (1 - ‖z‖ ^ 2)⁻¹
  set q := (‖z‖ ^ 2 * (1 - Real.log (‖z‖ ^ 2)))⁻¹
  have hre : |(inner ℂ z v).re| ≤ ‖inner ℂ z v‖ := Complex.abs_re_le_norm _
  have hpq : |p - q| ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two]
  calc |p - q| * (2 * |(inner ℂ z v).re|) ≤ (p + q) * (2 * ‖inner ℂ z v‖) := by gcongr
    _ ≤ _ := by linarith

/-- The sublevel sets of the exhaustion are compact: they are closed subsets of the shells
exp (1 - exp B) ≤ |z|² ≤ 1 - exp (-B). -/
private theorem isCompact_puncturedBallExhaustion_le [FiniteDimensional ℂ E] (B : ℝ) :
    IsCompact {z ∈ ball (0 : E) 1 \ {0} | puncturedBallExhaustion z ≤ B} := by
  let K : Set E := {z | Real.exp (1 - Real.exp B) ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 - Real.exp (-B)}
  have hn : Continuous (fun z : E => ‖z‖ ^ 2) := by fun_prop
  have hKc : IsClosed K := (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hKD : K ⊆ ball (0 : E) 1 \ {0} := by
    rintro z ⟨h1, h2⟩
    have := Real.exp_pos (-B)
    refine ⟨by simp only [mem_ball_zero_iff]; nlinarith [norm_nonneg z], ?_⟩
    rintro rfl
    have := Real.exp_pos (1 - Real.exp B)
    simp at h1; linarith
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hK : IsCompact K := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hKc
    (hKD.trans (sdiff_subset.trans ball_subset_closedBall))
  have hcont : ContinuousOn (puncturedBallExhaustion (E := E)) K := fun z hz =>
    (puncturedBallExhaustion_fderiv (hKD hz)).1.continuousAt.continuousWithinAt
  have h : {z ∈ ball (0 : E) 1 \ {0} | puncturedBallExhaustion z ≤ B} =
      K ∩ puncturedBallExhaustion ⁻¹' Iic B := by
    ext z
    refine ⟨fun ⟨hz, hB⟩ => ⟨?_, hB⟩, fun ⟨hz, hB⟩ => ⟨hKD hz, hB⟩⟩
    obtain ⟨h0, h1⟩ := norm_sq_mem_Ioo hz
    have hl := Real.log_neg h0 h1
    have h2 : Real.log (1 - ‖z‖ ^ 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h3 : 0 ≤ Real.log (1 - Real.log (‖z‖ ^ 2)) := Real.log_nonneg (by linarith)
    unfold puncturedBallExhaustion at hB
    constructor
    · apply (Real.le_log_iff_exp_le h0).mp
      have := (Real.log_le_iff_le_exp (by linarith : 0 < 1 - Real.log (‖z‖ ^ 2))).mp
        (by linarith : _ ≤ B)
      linarith
    · have := (Real.le_log_iff_exp_le (by linarith : 0 < 1 - ‖z‖ ^ 2)).mp (by linarith : -B ≤ _)
      linarith
  rw [h]
  exact hK.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hKc isClosed_Iic)
    inter_subset_left

/-- The punctured ball is connected in every complex dimension at least one, as the image of
(0, 1) × sphere under multiplication. -/
theorem isConnected_puncturedBall [FiniteDimensional ℂ E] [Nontrivial E] :
    IsConnected (ball (0 : E) 1 \ {0}) := by
  have hr : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, ← Nat.cast_one, Nat.cast_lt]
    have := finrank_real_of_complex E
    have := Module.finrank_pos (R := ℂ) (M := E)
    omega
  have h := ((isConnected_Ioo (zero_lt_one' ℝ)).prod
    (isConnected_sphere hr (0 : E) zero_le_one)).image (fun p : ℝ × E => p.1 • p.2) (by fun_prop)
  convert h using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr h2
    refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hz, by simpa using h1⟩, ?_⟩, ?_⟩
    · simp [norm_smul, hz.ne']
    · simp [smul_smul, hz.ne']
  · rintro ⟨⟨r, w⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    have h3 : ‖w‖ = 1 := by simpa using h3
    dsimp only at h1 h2
    refine ⟨by simpa [norm_smul, h3, abs_of_pos h1] using h2, ?_⟩
    have : w ≠ 0 := by rintro rfl; simp at h3
    simp [h1.ne', this]

/-- The unit ball without its center satisfies all hypotheses of the main theorems with the form
`puncturedBallForm`, in every finite dimension at least one. For the dimension two see
`not_isPseudoconvex_puncturedBall`. -/
theorem isBoundedCompleteKahlerDomain_puncturedBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] :
    IsBoundedCompleteKahlerDomain (ball (0 : E) 1 \ {0}) puncturedBallForm := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact .of_exhaustion (isOpen_ball.sdiff isClosed_singleton) isConnected_puncturedBall
    (isBounded_ball.subset sdiff_subset) isKahlerForm_puncturedBallForm
    (fun z hz v => (le_puncturedBallSpeed hz v).1)
    (fun z hz => (puncturedBallExhaustion_fderiv hz).1.contDiffWithinAt)
    (fun z hz v => abs_fderiv_puncturedBallExhaustion_le hz v)
    isCompact_puncturedBallExhaustion_le

/-! ## Failure of pseudoconvexity -/

/-- The unit ball of ℂ² without its center is not pseudoconvex: it has no continuous
plurisubharmonic exhaustion. For 0 < ε ≤ 1/2 the disc with center (0, ε) and radius 1/2 in the
first coordinate direction lies in the punctured ball, and its boundary lies in the compact shell
1/2 ≤ |z| ≤ 3/4. By the submean inequality the values of such a function at the points (0, ε)
would be at most its maximum over the shell, although these points tend to the center. -/
theorem not_isPseudoconvex_puncturedBall :
    ¬ IsPseudoconvex (ball (0 : EuclideanSpace ℂ (Fin 2)) 1 \ {0}) := by
  rintro ⟨-, u, hu, hpsh, hc⟩
  set D := ball (0 : EuclideanSpace ℂ (Fin 2)) 1 \ {0}
  let K : Set (EuclideanSpace ℂ (Fin 2)) := closedBall 0 (3 / 4) ∩ {z | 1 / 2 ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKD : K ⊆ D := by
    rintro z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp at h1 ⊢; linarith
    · rintro rfl; simp at h2; linarith
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hu.mono hKD)).bddAbove
  replace hC : ∀ z ∈ K, u z ≤ C := fun z hz => hC ⟨z, hz, rfl⟩
  let x : ℝ → EuclideanSpace ℂ (Fin 2) := fun ε => !₂[(0 : ℂ), (ε : ℂ)]
  let v : EuclideanSpace ℂ (Fin 2) := !₂[(1 / 2 : ℂ), 0]
  have hn : ∀ ε : ℝ, ∀ a : ℂ, ‖x ε + a • v‖ ^ 2 = ε ^ 2 + ‖a‖ ^ 2 / 4 := by
    intro ε a
    simp [x, v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    ring
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → x ε ∈ {z ∈ D | u z ≤ C} := by
    intro ε hε hε2
    have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → x ε + a • v ∈ D := by
      intro a ha
      have := hn ε a
      refine ⟨?_, ?_⟩
      · simp only [mem_ball_zero_iff]
        nlinarith [norm_nonneg (x ε + a • v), norm_nonneg a]
      · intro h0
        rw [mem_singleton_iff.mp h0] at this
        simp at this
        nlinarith [sq_nonneg ‖a‖]
    have hx : x ε ∈ D := by simpa using hdisc 0 (by simp)
    refine ⟨hx, ?_⟩
    have hcd : IsCompact ((fun a : ℂ => x ε + a • v) '' closedBall 0 1) :=
      (isCompact_closedBall _ _).image (by fun_prop)
    obtain ⟨M₀, hM₀⟩ := (hcd.image_of_continuousOn (hu.mono (by
      rintro _ ⟨a, ha, rfl⟩; exact hdisc a (by simpa using ha)))).bddAbove
    let M := max M₀ C
    have hM : ∀ a : ℂ, ‖a‖ ≤ 1 → u (x ε + a • v) ≤ M := fun a ha =>
      (hM₀ ⟨_, ⟨a, by simpa using ha, rfl⟩, rfl⟩).trans (le_max_left _ _)
    have h := hpsh.2.2 (x ε) v hdisc M (fun a ha => EReal.coe_le_coe_iff.mpr (hM a ha))
    have hlow : ENNReal.ofReal (M - C) ≤
        ∫⁻ a : Circle, deficit M (fun z => (u z : EReal)) (x ε + (a : ℂ) • v) ∂circleLaw := by
      calc ENNReal.ofReal (M - C) = ∫⁻ _ : Circle, ENNReal.ofReal (M - C) ∂circleLaw := by simp
        _ ≤ _ := by
          apply lintegral_mono
          intro a
          have hk : x ε + (a : ℂ) • v ∈ K := by
            have := hn ε a
            simp at this
            constructor
            · simp only [mem_closedBall_zero_iff]
              nlinarith [norm_nonneg (x ε + (a : ℂ) • v)]
            · change (1 / 2 : ℝ) ≤ ‖x ε + (a : ℂ) • v‖
              nlinarith [norm_nonneg (x ε + (a : ℂ) • v)]
          simp only [deficit]
          rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
          exact ENNReal.ofReal_le_ofReal (by linarith [hC _ hk])
    have h2 := hlow.trans h
    simp only [deficit] at h2
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] at h2
    have hMx : u (x ε) ≤ M := by simpa using hM 0 (by simp)
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h2
    linarith
  have hlim : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have hx : Continuous x := by
      simp only [x]; fun_prop
    have h0 : x 0 = 0 := by ext i; fin_cases i <;> simp [x]
    exact h0 ▸ (hx.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : (0 : EuclideanSpace ℂ (Fin 2)) ∈ {z ∈ D | u z ≤ C} := by
    refine (hc C).isClosed.mem_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with ε hε
    exact key ε hε.1 hε.2
  exact hmem.1.2 rfl

end KahlerExtension
