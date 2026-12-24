module

public import KahlerExtension.Foundations.Current.TestValue
public import KahlerExtension.Foundations.Levi.Levi
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The mixed Levi density on a two-plane

In Lemma 6.1 a lower bound for the Levi form gives a lower bound
for the contraction with each nonnegative form. The contraction uses
twice the exterior product on the ordered frame a, ia, b, ib.
-/

@[expose] public section

noncomputable section

open Complex Set
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The contraction of the real bilinear form `H` with the real two-form of `T` on the frame
a, ia, b, ib. It is a real number, the sum of four `cyclicValue` terms whose covectors are
H(·, b), H(·, ib), H(·, a) and H(·, ia). If `H` is the second derivative of a function u, these
covectors are the differentials of the derivatives of u along the frame vectors, as they occur in
Stokes' formula. -/
def planeHessian (T : E →L[ℂ] E) (a b : E) (H : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  cyclicValue (H.flip b) T a (I • a) b +
  cyclicValue (H.flip (I • b)) T a (I • a) (I • b) +
  cyclicValue (H.flip a) T b (I • b) a +
  cyclicValue (H.flip (I • a)) T b (I • b) (I • a)

/-- The same contraction applied to the second derivative of a function. -/
def planeLevi (T : E →L[ℂ] E) (a b : E) (u : E → ℝ) (z : E) : ℝ :=
  planeHessian T a b (fderiv ℝ (fderiv ℝ u) z)

variable (T : E →L[ℂ] E) (a b : E) (H : E →L[ℝ] E →L[ℝ] ℝ)

private theorem twoForm_jleft (T : E →L[ℂ] E) (v w : E) :
    realTwoForm T (I • v) w = -realTwoForm T v (I • w) := by
  simp [realTwoForm, map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]
  ring

private theorem plane_expand (T : E →L[ℂ] E) (a b : E)
    (H : E →L[ℝ] E →L[ℝ] ℝ) :
    planeHessian T a b H =
      realTwoForm T a (I • a) * (H b b + H (I • b) (I • b)) +
      realTwoForm T b (I • b) * (H a a + H (I • a) (I • a)) -
      realTwoForm T a (I • b) * (H a b + H b a + H (I • a) (I • b) + H (I • b) (I • a)) -
      realTwoForm T a b * (H (I • a) b + H b (I • a) - H a (I • b) - H (I • b) a) := by
  unfold planeHessian cyclicValue
  simp only [ContinuousLinearMap.flip_apply]
  have h₁ := realTwoForm_swap T a b
  have h₂ := realTwoForm_swap T a (I • b)
  have h₃ := realTwoForm_swap T (I • a) (I • b)
  rw [h₁, h₂, h₃, realTwoForm_jj T a b, twoForm_jleft T a b]
  ring

private theorem form_expansion (T : E →L[ℂ] E) (a b : E) (s t u : ℝ) :
    2 * formValue T (s • a + t • (I • a) + u • b) =
      (s ^ 2 + t ^ 2) * realTwoForm T a (I • a) +
      u ^ 2 * realTwoForm T b (I • b) +
      2 * s * u * realTwoForm T a (I • b) + 2 * t * u * realTwoForm T a b := by
  simp [formValue, realTwoForm, ← Complex.coe_smul, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Let `T` have nonnegative quadratic form, and let the real bilinear form H satisfy H(v,
v) + H(iv, iv) ≥ 0 for all `v`. Then the contraction `planeHessian` is nonnegative on every
frame. -/
theorem planeHessian_nonneg (hp : ∀ x : E, 0 ≤ formValue T x)
    (h : ∀ v, 0 ≤ H v v + H (I • v) (I • v)) : 0 ≤ planeHessian T a b H := by
  let p := realTwoForm T a (I • a)
  let r := realTwoForm T b (I • b)
  let A := realTwoForm T a (I • b)
  let B := realTwoForm T a b
  have hp0 : 0 ≤ p := by dsimp [p]; rw [realTwoForm_j]; nlinarith [hp a]
  have hr0 : 0 ≤ r := by dsimp [r]; rw [realTwoForm_j]; nlinarith [hp b]
  have hq (s t u : ℝ) : 0 ≤ (s ^ 2 + t ^ 2) * p + u ^ 2 * r +
      2 * s * u * A + 2 * t * u * B := by
    rw [← form_expansion T a b]
    exact mul_nonneg (by norm_num) (hp _)
  have hdet : 0 ≤ p * r - A ^ 2 - B ^ 2 := by
    by_cases hz : p = 0
    · have hA := discrim_le_zero (a := p) (b := 2 * A) (c := r) (fun x => by
        have hx := hq x 0 1
        nlinarith)
      have hB := discrim_le_zero (a := p) (b := 2 * B) (c := r) (fun x => by
        have hx := hq 0 x 1
        nlinarith)
      simp only [discrim, hz] at hA hB
      nlinarith [sq_nonneg A, sq_nonneg B]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
      have hx := hq (-A) (-B) p
      have hprod : 0 ≤ p * (p * r - A ^ 2 - B ^ 2) := by nlinarith
      nlinarith
  have hid : p * planeHessian T a b H =
      (H (p • b - A • a - B • (I • a)) (p • b - A • a - B • (I • a)) +
        H (I • (p • b - A • a - B • (I • a)))
          (I • (p • b - A • a - B • (I • a)))) +
      (p * r - A ^ 2 - B ^ 2) * (H a a + H (I • a) (I • a)) := by
    rw [plane_expand]
    simp only [smul_sub, smul_comm I (_ : ℝ), smul_smul, Complex.I_mul_I,
      neg_one_smul, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, map_neg, neg_apply]
    dsimp [p, r, A, B]
    ring
  by_cases hz : p = 0
  · have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rw [plane_expand]
    change 0 ≤ p * _ + r * _ - A * _ - B * _
    rw [hz, hA, hB]
    simp only [zero_mul, zero_add, sub_zero]
    exact mul_nonneg hr0 (h a)
  · have hh := h (p • b - A • a - B • (I • a))
    have hpH : 0 ≤ p * planeHessian T a b H := by
      rw [hid]
      exact add_nonneg hh (mul_nonneg hdet (h a))
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
    nlinarith

private theorem planeHessian_sub (T : E →L[ℂ] E) (a b : E)
    (H K : E →L[ℝ] E →L[ℝ] ℝ) :
    planeHessian T a b (H - K) = planeHessian T a b H - planeHessian T a b K := by
  simp only [planeHessian, cyclicValue, ContinuousLinearMap.flip_apply, sub_apply]
  ring

private theorem planeHessian_reference (T : E →L[ℂ] E) (a b : E) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    planeHessian T a b ((2 * c) • innerSL ℝ) =
      8 * c * (formValue T a + formValue T b) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab]; simp
  rw [plane_expand, realTwoForm_j, realTwoForm_j]
  simp only [smul_apply, smul_eq_mul]
  simp only [innerSL, LinearMap.mkContinuous₂_apply, innerₛₗ_apply_apply, real_inner_eq_re_inner, inner_smul_left,
    inner_smul_right, hab, hba, mul_zero, map_zero, Complex.conj_I,
    mul_neg, ← mul_assoc, Complex.I_mul_I, neg_neg]
  simp only [one_mul]
  simp only [← real_inner_eq_re_inner (𝕜 := ℂ), real_inner_self_eq_norm_sq, ha, hb]
  ring

private theorem reference_pair (c : ℝ) (v : E) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    ((2 * c) • innerSL ℝ) v v + ((2 * c) • innerSL ℝ) (I • v) (I • v) =
      4 * c * ‖v‖ ^ 2 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  simp only [smul_apply, smul_eq_mul, innerSL, LinearMap.mkContinuous₂_apply,
    innerₛₗ_apply_apply, real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]
  ring

/-- Let `T` have nonnegative quadratic form, let `a` and `b` be orthonormal, and let the Levi form
of u at `z` be at least `c` times the squared norm. Then the density `planeLevi` is at least 8c
times the sum of the values of the quadratic form on `a` and `b`. The real number `c` may have any
sign. -/
theorem planeLevi_lower (hp : ∀ x : E, 0 ≤ formValue T x)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    {u : E → ℝ} {z : E} {c : ℝ} (hl : ∀ v, c * ‖v‖ ^ 2 ≤ leviValue u z v) :
    8 * c * (formValue T a + formValue T b) ≤ planeLevi T a b u z := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let G : E →L[ℝ] E →L[ℝ] ℝ := (2 * c) • innerSL ℝ
  let H := fderiv ℝ (fderiv ℝ u) z
  have hn : ∀ v, 0 ≤ (H - G) v v + (H - G) (I • v) (I • v) := by
    intro v
    have hh := hl v
    have hr := reference_pair c v
    change G v v + G (I • v) (I • v) = 4 * c * ‖v‖ ^ 2 at hr
    change c * ‖v‖ ^ 2 ≤ (H v v + H (I • v) (I • v)) / 4 at hh
    simp only [sub_apply]
    linarith
  have hv := planeHessian_nonneg T a b (H - G) hp hn
  rw [planeHessian_sub, planeHessian_reference T a b c ha hb hab] at hv
  change 8 * c * (formValue T a + formValue T b) ≤ planeHessian T a b H
  linarith

/-- Let `T` have nonnegative quadratic form, let `a` and `b` be orthonormal, and let the Levi form
of u at `z` be at most `c` times the squared norm. Then the density `planeLevi` is at most 8c times
the sum of the values of the quadratic form on `a` and `b`. -/
theorem planeLevi_upper (hp : ∀ x : E, 0 ≤ formValue T x)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    {u : E → ℝ} {z : E} {c : ℝ} (hl : ∀ v, leviValue u z v ≤ c * ‖v‖ ^ 2) :
    planeLevi T a b u z ≤ 8 * c * (formValue T a + formValue T b) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let G : E →L[ℝ] E →L[ℝ] ℝ := (2 * c) • innerSL ℝ
  let H := fderiv ℝ (fderiv ℝ u) z
  have hn : ∀ v, 0 ≤ (G - H) v v + (G - H) (I • v) (I • v) := by
    intro v
    have hh := hl v
    have hr := reference_pair c v
    change G v v + G (I • v) (I • v) = 4 * c * ‖v‖ ^ 2 at hr
    change (H v v + H (I • v) (I • v)) / 4 ≤ c * ‖v‖ ^ 2 at hh
    simp only [sub_apply]
    linarith
  have hv := planeHessian_nonneg T a b (G - H) hp hn
  rw [planeHessian_sub, planeHessian_reference T a b c ha hb hab] at hv
  change planeHessian T a b H ≤ 8 * c * (formValue T a + formValue T b)
  linarith

end KahlerExtension
