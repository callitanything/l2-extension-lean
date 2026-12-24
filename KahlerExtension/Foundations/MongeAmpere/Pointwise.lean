module

public import KahlerExtension.Foundations.MongeAmpere.Stokes
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity
public import KahlerExtension.Foundations.MongeAmpere.FrameDensity

/-!
# The Monge-Ampere density on a frame: pointwise facts

The density of a smooth function on an orthonormal frame is the determinant
of its Levi matrix on the frame. The trace of the cofactor matrix is the sum
of the densities over the frames with one vector removed.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : Set E} {m : ℕ} {u f : E → ℝ}

/-- The function `tracePair` is nonnegative on two positive semidefinite matrices. -/
theorem tracePair_nonneg {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ tracePair A B :=
  (Complex.le_def.mp (PosSemidef.trace_mul_nonneg_of_posSemidef hA hB)).1

/-- If `A` and `C - B` are positive semidefinite, then `tracePair A B` is at most
`tracePair A C`. -/
theorem tracePair_mono {A B C : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef)
    (h : (C - B).PosSemidef) : tracePair A B ≤ tracePair A C := trace_mul_le hA h

/-- Pairing `A` with `K` times the identity gives `K` times the real part of the trace of `A`. -/
theorem tracePair_smul_one (A : Matrix (Fin m) (Fin m) ℂ) (K : ℝ) :
    tracePair A ((K : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) = K * A.trace.re := by
  simp [tracePair]

/-- The form `gradPair A` of a positive semidefinite matrix is nonnegative on the diagonal. -/
theorem gradPair_nonneg {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (p : Fin m → ℂ) :
    0 ≤ gradPair A p p := hA.re_dotProduct_nonneg p

/-- The trace of a positive semidefinite matrix has nonnegative real part. -/
theorem trace_re_nonneg {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.le_def.mp hA.trace_nonneg).1

/-- The form `gradPair A` is additive in its first vector. -/
theorem gradPair_add_left (A : Matrix (Fin m) (Fin m) ℂ) (p p' q : Fin m → ℂ) :
    gradPair A (p + p') q = gradPair A p q + gradPair A p' q := by
  simp [gradPair, mulVec_add]

/-- The form `gradPair A` is homogeneous for real scalars in its first vector. -/
theorem gradPair_smul_left (A : Matrix (Fin m) (Fin m) ℂ) (t : ℝ) (p q : Fin m → ℂ) :
    gradPair A ((t : ℂ) • p) q = t * gradPair A p q := by
  simp [gradPair, mulVec_smul]

/-- The weighted arithmetic-geometric inequality for a positive form. -/
theorem gradPair_le {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (p q : Fin m → ℂ)
    {t : ℝ} (ht : 0 < t) :
    |gradPair A p q| ≤ t * gradPair A q q + (4 * t)⁻¹ * gradPair A p p := by
  have key (c : ℝ) : 0 ≤ gradPair A p p + 2 * c * gradPair A p q + c ^ 2 * gradPair A q q := by
    have h := gradPair_nonneg hA (p + (c : ℂ) • q)
    have h1 : gradPair A (p + (c : ℂ) • q) (p + (c : ℂ) • q) =
        gradPair A p p + 2 * c * gradPair A p q + c ^ 2 * gradPair A q q := by
      rw [gradPair_add_left, gradPair_smul_left, gradPair_symm hA.1 p, gradPair_symm hA.1 q,
        gradPair_add_left, gradPair_add_left, gradPair_smul_left, gradPair_smul_left,
        gradPair_symm hA.1 q p]
      ring
    rwa [h1] at h
  have h4 : 0 < 4 * t := by positivity
  rw [abs_le]
  constructor
  · have h := mul_nonneg (inv_pos.mpr h4).le (key (2 * t))
    have he : (4 * t)⁻¹ * (gradPair A p p + 2 * (2 * t) * gradPair A p q +
        (2 * t) ^ 2 * gradPair A q q) =
        (4 * t)⁻¹ * gradPair A p p + gradPair A p q + t * gradPair A q q := by
      field_simp
      ring
    rw [he] at h
    linarith
  · have h := mul_nonneg (inv_pos.mpr h4).le (key (-(2 * t)))
    have he : (4 * t)⁻¹ * (gradPair A p p + 2 * (-(2 * t)) * gradPair A p q +
        (-(2 * t)) ^ 2 * gradPair A q q) =
        (4 * t)⁻¹ * gradPair A p p - gradPair A p q + t * gradPair A q q := by
      field_simp
      ring
    rw [he] at h
    linarith

/-- A rank one matrix below `Q` gives a bound of the energy by a trace. -/
theorem gradPair_le_tracePair {A Q : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef)
    (hQ : Q.IsHermitian) (p : Fin m → ℂ)
    (h : ∀ x : Fin m → ℂ, Complex.normSq (star x ⬝ᵥ p) ≤ (star x ⬝ᵥ (Q *ᵥ x)).re) :
    gradPair A p p ≤ tracePair A Q := by
  have h1 : gradPair A p p = tracePair A (vecMulVec p (star p)) := by
    unfold gradPair tracePair
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [h1]
  apply tracePair_mono hA
  have hr := (posSemidef_vecMulVec_self_star p).1
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hQ.sub hr) fun x => ?_
  have him : ((star x ⬝ᵥ ((Q - vecMulVec p (star p)) *ᵥ x))).im = 0 :=
    (hQ.sub hr).im_star_dotProduct_mulVec_self x
  rw [Complex.le_def]
  refine ⟨?_, him.symm⟩
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, vecMulVec_mulVec]
  have h2 : star x ⬝ᵥ (MulOpposite.op (star p ⬝ᵥ x) • p) =
      ((Complex.normSq (star x ⬝ᵥ p) : ℝ) : ℂ) := by
    rw [dotProduct_smul, op_smul_eq_mul, ← Complex.mul_conj]
    congr 1
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2, Complex.ofReal_re]
  simpa using h x

/-- The complex linear part of a real functional at the vector ∑ x̄ⱼ eⱼ is the sum of its values at
the frame vectors with the coefficients x̄ⱼ. -/
theorem dzPart_sum (L : E →L[ℝ] ℝ) (e : Fin m → E) (x : Fin m → ℂ) :
    dzPart L (∑ j, conj (x j) • e j) = star x ⬝ᵥ (fun j => dzPart L (e j)) := by
  have hadd (a b : E) : dzPart L (a + b) = dzPart L a + dzPart L b := by
    simp [dzPart, smul_add]
    ring
  have hsm (c : ℂ) (a : E) : dzPart L (c • a) = c * dzPart L a := by
    have h1 : c • a = c.re • a + c.im • (Complex.I • a) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have h2 : Complex.I • c • a = (-c.im) • a + c.re • (Complex.I • a) := by
      rw [h1, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ)]
      simp [smul_smul]
      abel
    unfold dzPart
    rw [h2, h1]
    simp only [map_add, map_smul, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  let φ : E →+ ℂ := ⟨⟨dzPart L, by simp [dzPart]⟩, hadd⟩
  have h : φ (∑ j, conj (x j) • e j) = ∑ j, φ (conj (x j) • e j) := map_sum φ _ _
  change dzPart L _ = ∑ j, dzPart L _ at h
  rw [h]
  simp only [hsm, dotProduct, Pi.star_apply]
  rfl

/-- Suppose that the squared modulus of the complex linear part of the derivative of f at `z` is
bounded in every direction `v` by `c` times `formValue T v`. For a positive semidefinite matrix `A`,
the energy of the frame gradient of f against `A` is at most `c` times the pairing of `A` with the
frame matrix of `T`. -/
theorem gradPair_le_form {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (e : Fin m → E)
    {T : E →L[ℂ] E} {c : ℝ} {z : E}
    (h : ∀ v, Complex.normSq (dzPart (fderiv ℝ f z) v) ≤ c * formValue T v) :
    gradPair A (frameGrad e f z) (frameGrad e f z) ≤ c * tracePair A (frameMatrix e T) := by
  have hQ : ((c : ℂ) • frameMatrix e T).IsHermitian := by
    ext i j
    have := (frameMatrix_isHermitian e T).apply i j
    simp [this]
  have h1 := gradPair_le_tracePair hA hQ (frameGrad e f z) (by
    intro x
    have h2 := dzPart_sum (fderiv ℝ f z) e x
    unfold frameGrad
    rw [← h2, smul_mulVec, dotProduct_smul, frameMatrix_quadratic]
    simpa using h _)
  refine h1.trans (le_of_eq ?_)
  simp [tracePair]

/-- Suppose that the squared modulus of the complex linear part of the derivative of f at `z` is at
most `K` ‖v‖² in every direction `v`. On an orthonormal frame, the energy of the frame gradient of f
against a positive semidefinite matrix `A` is at most `K` times the trace of `A`. -/
theorem gradPair_le_norm {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) {e : Fin m → E}
    (he : Orthonormal ℂ e) {K : ℝ} {z : E}
    (h : ∀ v, Complex.normSq (dzPart (fderiv ℝ f z) v) ≤ K * ‖v‖ ^ 2) :
    gradPair A (frameGrad e f z) (frameGrad e f z) ≤ K * A.trace.re := by
  have hQ : ((K : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← tracePair_smul_one]
  apply gradPair_le_tracePair hA hQ
  intro x
  have h2 := dzPart_sum (fderiv ℝ f z) e x
  unfold frameGrad
  rw [← h2, smul_mulVec, one_mulVec, dotProduct_smul, frame_norm_sq he]
  have := h (∑ j, conj (x j) • e j)
  rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact this

variable [FiniteDimensional ℂ E]

/-- The Levi matrix of a function on a frame. -/
abbrev leviMatrix (e : Fin m → E) (u : E → ℝ) (z : E) : Matrix (Fin m) (Fin m) ℂ :=
  frameMatrix e (smoothLeviField u z)

/-- The Monge-Ampere density on a frame. -/
def frameMA (e : Fin m → E) (u : E → ℝ) (z : E) : ℝ := (leviMatrix e u z).det.re

/-- For two vectors the twice-wedge normalization of `planeMongeAmpere` is
sixteen times the determinant on the frame. -/
theorem planeMongeAmpere_eq_frameMA (hu : ContDiff ℝ ∞ u) (e : Fin 2 → E) (z : E) :
    planeMongeAmpere u (e 0) (e 1) z = 16 * frameMA e u z := by
  rw [planeMongeAmpere_eq_frameSquare hu, frameMA, leviMatrix, Matrix.det_fin_two]
  set T := smoothLeviField u z
  have h0 (v : E) : realTwoForm T v v = 0 := by simp [realTwoForm]
  have hj : realTwoForm T (e 1) (Complex.I • e 0) = realTwoForm T (e 0) (Complex.I • e 1) := by
    simp [realTwoForm, map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]
    ring
  have hs := realTwoForm_swap T (e 0) (e 1)
  simp only [frameMatrix_apply, frameSquare, h0, hj, hs]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The Levi matrix of a smooth function is positive semidefinite at a point where its Levi form is
nonnegative in all directions. -/
theorem leviMatrix_posSemidef (hu : ContDiff ℝ ∞ u) (e : Fin m → E) {z : E}
    (h : ∀ v, 0 ≤ leviValue u z v) : (leviMatrix e u z).PosSemidef := by
  apply frameMatrix_posSemidef
  intro v
  rw [(smoothLeviField_spec hu).2.2.1]
  exact h v

/-- If the Levi form of a smooth function at `z` is at most `K` times the squared norm, then on an
orthonormal frame `K` times the identity minus its Levi matrix at `z` is positive semidefinite. -/
theorem leviMatrix_le (hu : ContDiff ℝ ∞ u) {e : Fin m → E} (he : Orthonormal ℂ e) {z : E}
    {K : ℝ} (h : ∀ v, leviValue u z v ≤ K * ‖v‖ ^ 2) :
    ((K : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - leviMatrix e u z).PosSemidef := by
  apply frameMatrix_le he
  intro v
  rw [(smoothLeviField_spec hu).2.2.1]
  exact h v

/-- The Levi matrix of a test on `S` is positive semidefinite at every point of `S`. -/
theorem IsUnitLeviTest.leviMatrix_psd (hu : IsUnitLeviTest S u) (e : Fin m → E) {z : E}
    (hz : z ∈ S) : (leviMatrix e u z).PosSemidef :=
  leviMatrix_posSemidef hu.1 e (hu.2 z hz).2

/-- The cofactor matrix of the Levi matrix of a test on `S` is positive semidefinite at every point
of `S`. -/
theorem IsUnitLeviTest.cof_psd (hu : IsUnitLeviTest S u) (e : Fin m → E) {z : E}
    (hz : z ∈ S) : (leviMatrix e u z).adjugate.PosSemidef :=
  adjugate_posSemidef (hu.leviMatrix_psd e hz)

/-- The Monge-Ampere density on any frame of a test on `S` is nonnegative at every point of `S`. -/
theorem IsUnitLeviTest.frameMA_nonneg (hu : IsUnitLeviTest S u) (e : Fin m → E) {z : E}
    (hz : z ∈ S) : 0 ≤ frameMA e u z :=
  (Complex.le_def.mp (hu.leviMatrix_psd e hz).det_nonneg).1

/-- Pairing the Levi matrix with its own cofactor matrix gives `m` times the Monge-Ampere density,
where `m` is the length of the frame. -/
theorem tracePair_cofactor (e : Fin m → E) (u : E → ℝ) (z : E) :
    tracePair (leviMatrix e u z).adjugate (leviMatrix e u z) = m * frameMA e u z := by
  unfold tracePair frameMA
  rw [adjugate_mul, trace_smul, trace_one]
  simp [mul_comm]

/-- The real part of the trace of the cofactor matrix of the Levi matrix is the sum of the
Monge-Ampere densities on the frames with one vector removed. -/
theorem cofactor_trace (e : Fin (m + 1) → E) (u : E → ℝ) (z : E) :
    (leviMatrix e u z).adjugate.trace.re =
      ∑ i : Fin (m + 1), frameMA (e ∘ i.succAbove) u z := by
  rw [adjugate_trace, Complex.re_sum]
  rfl

/-- The Monge-Ampere density of a smooth function on a frame is continuous. -/
theorem frameMA_continuous (hu : ContDiff ℝ ∞ u) (e : Fin m → E) : Continuous (frameMA e u) := by
  unfold frameMA
  exact Complex.continuous_re.comp (frameMatrix_levi_continuous hu e).matrix_det

/-- The cofactor matrix of the Levi matrix of a smooth function is continuous. -/
theorem cofactor_continuous (hu : ContDiff ℝ ∞ u) (e : Fin m → E) :
    Continuous (fun z => (leviMatrix e u z).adjugate) :=
  (frameMatrix_levi_continuous hu e).matrix_adjugate

/-- The cofactor matrix of the Levi matrix of a smooth function is continuously differentiable and
divergence free on the whole space. -/
theorem cofactor_field (hu : ContDiff ℝ ∞ u) (e : Fin m → E) :
    IsCofactorField univ e (fun z => (leviMatrix e u z).adjugate) :=
  isCofactorField_adjugate isOpen_univ
    ((smoothLeviField_spec hu).1.of_le (by simp)).contDiffOn (smoothLeviField_spec hu).2.1 e

end KahlerExtension
