module

public import KahlerExtension.Foundations.MongeAmpere.Matrix
public import KahlerExtension.Foundations.Current.RealIdentities
public import KahlerExtension.Foundations.Current.ClassicalForm
public import KahlerExtension.Foundations.Weak.Phase
public import KahlerExtension.Foundations.MongeAmpere.SmoothMA

/-!
# Hermitian matrices on a complex frame

A frame is a finite family of vectors. The Hermitian part of an operator
field gives a matrix field on it. For the Levi field of a smooth function
the entries are the mixed complex second derivatives. If the field is
closed then its cofactor matrix is divergence free.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {N : Set E} {T : E → E →L[ℂ] E} {m : ℕ}

/-- The Hermitian part of an operator on a frame. The first index is holomorphic. -/
def frameMatrix (e : Fin m → E) (T : E →L[ℂ] E) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => (⟪e k, T (e j)⟫_ℂ + conj ⟪e j, T (e k)⟫_ℂ) / 2

/-- The entries of the frame matrix in terms of the real two-form ω of `T`: the entry with indices
`j`, `k` is (ω(eₖ, i eⱼ) + i ω(eₖ, eⱼ)) / 2. -/
theorem frameMatrix_apply (e : Fin m → E) (T : E →L[ℂ] E) (j k : Fin m) :
    frameMatrix e T j k = ((realTwoForm T (e k) (Complex.I • e j) : ℂ) +
      Complex.I * (realTwoForm T (e k) (e j) : ℂ)) / 2 := by
  apply Complex.ext
  · simp [frameMatrix, realTwoForm, inner_smul_left, inner_smul_right]
    exact inner_re_symm (𝕜 := ℂ) _ _
  · have h := inner_im_symm (𝕜 := ℂ) (T (e k)) (e j)
    simp only [RCLike.im_to_complex] at h
    simp [frameMatrix, realTwoForm, inner_smul_left, inner_smul_right, h]
    ring

/-- The matrix of the Hermitian part of an operator on a frame is Hermitian. The operator itself
need not be self-adjoint. -/
theorem frameMatrix_isHermitian (e : Fin m → E) (T : E →L[ℂ] E) :
    (frameMatrix e T).IsHermitian := by
  ext j k
  simp [frameMatrix, conjTranspose_apply, add_comm]

/-- The frame matrix is real affine along the line `A + s B` of operators. -/
theorem frameMatrix_line (e : Fin m → E) (A B : E →L[ℂ] E) (s : ℝ) :
    frameMatrix e (A + s • B) = frameMatrix e A + (s : ℂ) • frameMatrix e B := by
  ext j k
  simp [frameMatrix, inner_add_right, ← Complex.coe_smul, inner_smul_right]
  ring

/-- The frame matrix of a difference of operators is the difference of the frame matrices. -/
theorem frameMatrix_sub (e : Fin m → E) (A B : E →L[ℂ] E) :
    frameMatrix e (A - B) = frameMatrix e A - frameMatrix e B := by
  ext j k
  simp [frameMatrix, inner_sub_right]
  ring

/-- The quadratic form of the frame matrix at `x` is the quadratic form of `T` at the vector
∑ x̄ⱼ eⱼ. The coefficients are conjugated because the first index is holomorphic. -/
theorem frameMatrix_quadratic (e : Fin m → E) (T : E →L[ℂ] E) (x : Fin m → ℂ) :
    star x ⬝ᵥ (frameMatrix e T *ᵥ x) = (formValue T (∑ j, conj (x j) • e j) : ℂ) := by
  set w := ∑ j, conj (x j) • e j with hw
  have h1 : ⟪w, T w⟫_ℂ = ∑ j, ∑ k, conj (x j) * x k * ⟪e k, T (e j)⟫_ℂ := by
    rw [hw, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [inner_smul_left, inner_smul_right]
    ring
  have h2 : conj ⟪w, T w⟫_ℂ = ∑ j, ∑ k, conj (x j) * x k * conj ⟪e j, T (e k)⟫_ℂ := by
    rw [h1]
    simp only [map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 : (formValue T w : ℂ) = (⟪w, T w⟫_ℂ + conj ⟪w, T w⟫_ℂ) / 2 := by
    rw [Complex.add_conj]
    simp [formValue]
  rw [h3, h2, h1]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, frameMatrix, of_apply,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

/-- If the quadratic form of `T` is nonnegative, then its matrix on every frame is positive
semidefinite. -/
theorem frameMatrix_posSemidef (e : Fin m → E) {T : E →L[ℂ] E}
    (hT : ∀ v, 0 ≤ formValue T v) : (frameMatrix e T).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (frameMatrix_isHermitian e T) fun x => ?_
  rw [frameMatrix_quadratic]
  exact_mod_cast hT _

/-- For an orthonormal frame the squared Euclidean norm of the coefficient vector `x` is the squared
norm of the vector ∑ x̄ⱼ eⱼ. -/
theorem frame_norm_sq {e : Fin m → E} (he : Orthonormal ℂ e) (x : Fin m → ℂ) :
    star x ⬝ᵥ x = ((‖∑ j, conj (x j) • e j‖ ^ 2 : ℝ) : ℂ) := by
  have h : ⟪∑ j, conj (x j) • e j, ∑ j, conj (x j) • e j⟫_ℂ = ∑ j, conj (x j) * x j := by
    rw [he.inner_sum]
    simp [mul_comm]
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [dotProduct, Pi.star_apply]
  push_cast
  exact h.symm

/-- If the quadratic form of `T` is at most `K` times the squared norm, then on an orthonormal frame
`K` times the identity minus the frame matrix is positive semidefinite. -/
theorem frameMatrix_le {e : Fin m → E} (he : Orthonormal ℂ e) {T : E →L[ℂ] E} {K : ℝ}
    (hT : ∀ v, formValue T v ≤ K * ‖v‖ ^ 2) :
    ((K : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - frameMatrix e T).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · apply IsHermitian.sub _ (frameMatrix_isHermitian e T)
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      frameMatrix_quadratic, frame_norm_sq he, smul_eq_mul]
    have := hT (∑ j, conj (x j) • e j)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    linarith

/-- The complex derivative of type `(1,0)` of a complex valued function. -/
def dzC (F : E → ℂ) (z v : E) : ℂ :=
  (fderiv ℝ F z v - Complex.I * fderiv ℝ F z (Complex.I • v)) / 2

/-- The components of the `(1,0)` derivative of a real function. -/
def frameGrad (e : Fin m → E) (f : E → ℝ) (z : E) : Fin m → ℂ :=
  fun j => dzPart (fderiv ℝ f z) (e j)

/-- The entries of the frame matrix of a continuously differentiable operator field are continuously
differentiable on the same set. -/
theorem frameMatrix_entry_contDiffOn (hT : ContDiffOn ℝ 1 T N) (e : Fin m → E) (j k : Fin m) :
    ContDiffOn ℝ 1 (fun z => frameMatrix e (T z) j k) N := by
  simp only [frameMatrix_apply]
  have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (realTwoForm_contDiffOn hT (e k) (Complex.I • e j))
  have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn (realTwoForm_contDiffOn hT (e k) (e j))
  exact (h1.add (contDiffOn_const.mul h2)).div_const 2

/-- The real derivative of an entry of the frame matrix, in terms of the derivatives of the two real
two-form coefficients in `frameMatrix_apply`. The field is continuously differentiable on the open
set `N`, and the point lies in `N`. -/
theorem fderiv_frameMatrix (hN : IsOpen N) (hT : ContDiffOn ℝ 1 T N) (e : Fin m → E)
    {z : E} (hz : z ∈ N) (j k : Fin m) (v : E) :
    fderiv ℝ (fun w => frameMatrix e (T w) j k) z v =
      ((fderiv ℝ (fun w => realTwoForm (T w) (e k) (Complex.I • e j)) z v : ℂ) +
        Complex.I * (fderiv ℝ (fun w => realTwoForm (T w) (e k) (e j)) z v : ℂ)) / 2 := by
  have hd (a b : E) : HasFDerivAt (fun w => realTwoForm (T w) a b)
      (fderiv ℝ (fun w => realTwoForm (T w) a b) z) z :=
    (((realTwoForm_contDiffOn hT a b).differentiableOn (by norm_num) z hz).differentiableAt
      (hN.mem_nhds hz)).hasFDerivAt
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (hd (e k) (Complex.I • e j))
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z (hd (e k) (e j))).const_mul Complex.I
  have h := (h1.add h2).mul_const ((2 : ℂ)⁻¹)
  have he : (fun w => frameMatrix e (T w) j k) = (fun w =>
      ((Complex.ofRealCLM ∘ fun w => realTwoForm (T w) (e k) (Complex.I • e j)) w +
        Complex.I * (Complex.ofRealCLM ∘ fun w => realTwoForm (T w) (e k) (e j)) w) *
        (2 : ℂ)⁻¹) := by
    funext w
    simp [frameMatrix_apply, div_eq_mul_inv]
  rw [he]
  have h' := h.fderiv
  simp only [Pi.add_apply] at h'
  rw [h']
  simp [div_eq_mul_inv]
  ring

/-- Closedness is the symmetry of the first derivatives in the two holomorphic indices. -/
theorem dzC_frameMatrix_symm (hN : IsOpen N) (hT : ContDiffOn ℝ 1 T N)
    (hc : IsClassicallyClosed N T) (e : Fin m → E) {z : E} (hz : z ∈ N) (l j k : Fin m) :
    dzC (fun w => frameMatrix e (T w) j k) z (e l) =
      dzC (fun w => frameMatrix e (T w) l k) z (e j) := by
  have hsw (a b v : E) : fderiv ℝ (fun w => realTwoForm (T w) a b) z v =
      - fderiv ℝ (fun w => realTwoForm (T w) b a) z v := by
    have : (fun w => realTwoForm (T w) a b) = fun w => - realTwoForm (T w) b a := by
      funext w; exact realTwoForm_swap _ _ _
    rw [this, fderiv_fun_neg]; rfl
  have hJ (a b v : E) : fderiv ℝ (fun w => realTwoForm (T w) (Complex.I • a) b) z v =
      - fderiv ℝ (fun w => realTwoForm (T w) a (Complex.I • b)) z v := by
    have : (fun w => realTwoForm (T w) (Complex.I • a) b) =
        fun w => - realTwoForm (T w) a (Complex.I • b) := by
      funext w
      have := realTwoForm_jj (T w) (Complex.I • a) b
      rw [← this, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp [realTwoForm]
      ring
    rw [this, fderiv_fun_neg]; rfl
  have hJJ (a b v : E) : fderiv ℝ (fun w => realTwoForm (T w) (Complex.I • a) (Complex.I • b)) z v =
      fderiv ℝ (fun w => realTwoForm (T w) a b) z v := by
    simp only [realTwoForm_jj]
  have c1 := hc z hz (e l) (Complex.I • e j) (e k)
  have c2 := hc z hz (Complex.I • e l) (e j) (e k)
  have c3 := hc z hz (e l) (e j) (e k)
  have c4 := hc z hz (Complex.I • e l) (Complex.I • e j) (e k)
  rw [hsw (Complex.I • e j) (e k)] at c1
  rw [hsw (e j) (e k), hJ (e l) (e j)] at c2
  rw [hsw (e j) (e k)] at c3
  rw [hsw (Complex.I • e j) (e k), hJJ] at c4
  simp only [dzC, fderiv_frameMatrix hN hT e hz]
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- Derivative of one entry of the cofactor matrix. -/
theorem fderiv_adjugate {M : E → Matrix (Fin m) (Fin m) ℂ} {z : E}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (k j : Fin m) (v : E) :
    fderiv ℝ (fun w => (M w).adjugate k j) z v =
      ∑ i, (((M z).updateRow j (Pi.single k 1)).updateRow i
        (if i = j then 0 else fun b => fderiv ℝ (fun w => M w i b) z v)).det := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hent (i b : Fin m) : HasDerivAt (fun t : ℝ => M (z + t • v) i b)
      (fderiv ℝ (fun w => M w i b) z v) 0 := by
    have h := (hM i b).hasFDerivAt
    have h' : HasFDerivAt (fun w => M w i b) (fderiv ℝ (fun w => M w i b) z)
        (z + (0 : ℝ) • v) := by simpa using h
    exact h'.comp_hasDerivAt (0 : ℝ) hline
  have h := hasDerivAt_det (s := 0)
    (M := fun t : ℝ => (M (z + t • v)).updateRow j (Pi.single k 1))
    (M' := Matrix.of fun i => if i = j then 0 else fun b => fderiv ℝ (fun w => M w i b) z v) (by
      intro i b
      by_cases hij : i = j
      · subst hij
        simpa using hasDerivAt_const (0 : ℝ) ((Pi.single k 1 : Fin m → ℂ) b)
      · simpa [updateRow_ne hij, hij] using hent i b)
  have hd : DifferentiableAt ℝ (fun w => (M w).adjugate k j) z := by
    simp only [adjugate_apply, det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    have hent' (i : Fin m) : DifferentiableAt ℝ
        (fun y => (M y).updateRow j (Pi.single k 1) (σ i) i) z := by
      by_cases hij : σ i = j
      · simp [hij]
      · simpa [updateRow_ne hij] using hM (σ i) i
    exact (HasFDerivAt.finsetProd fun i _ => (hent' i).hasFDerivAt).differentiableAt
  have hd' : HasFDerivAt (fun w => (M w).adjugate k j) (fderiv ℝ (fun w => (M w).adjugate k j) z)
      (z + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have h2 := hd'.comp_hasDerivAt (0 : ℝ) hline
  have h3 : HasDerivAt (fun t : ℝ => (M (z + t • v)).adjugate k j) _ 0 := h2
  simp only [adjugate_apply] at h3
  have := h3.unique h
  simp only [zero_smul, add_zero] at this
  simp only [adjugate_apply]
  exact this

/-- The (1,0) derivative of an entry of the cofactor matrix, as a sum of determinants in which one
further row is replaced by the (1,0) derivatives of its entries. The matrix entries are assumed to
be real differentiable at `z`. -/
theorem dzC_adjugate {M : E → Matrix (Fin m) (Fin m) ℂ} {z : E}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (k j : Fin m) (v : E) :
    dzC (fun w => (M w).adjugate k j) z v =
      ∑ i, (((M z).updateRow j (Pi.single k 1)).updateRow i
        (if i = j then 0 else fun b => dzC (fun w => M w i b) z v)).det := by
  unfold dzC
  rw [fderiv_adjugate hM, fderiv_adjugate hM, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · have h0 (A : Matrix (Fin m) (Fin m) ℂ) : (A.updateRow i 0).det = 0 :=
      det_eq_zero_of_row_eq_zero i (by simp)
    subst hij
    simp [h0]
  · simp only [hij, ite_false]
    set B := (M z).updateRow j (Pi.single k 1)
    have he : (fun b => (fderiv ℝ (fun w => M w i b) z v -
        Complex.I * fderiv ℝ (fun w => M w i b) z (Complex.I • v)) / 2) =
        (2 : ℂ)⁻¹ • ((fun b => fderiv ℝ (fun w => M w i b) z v) +
          (-Complex.I) • fun b => fderiv ℝ (fun w => M w i b) z (Complex.I • v)) := by
      funext b
      simp
      ring
    rw [he, det_updateRow_smul, det_updateRow_add, det_updateRow_smul]
    ring

/-- A matrix field which can be used in Stokes' formula on the frame. -/
structure IsCofactorField (N : Set E) (e : Fin m → E)
    (C : E → Matrix (Fin m) (Fin m) ℂ) : Prop where
  /-- Every entry is continuously differentiable on `N`. -/
  smooth : ∀ k j, ContDiffOn ℝ 1 (fun z => C z k j) N
  /-- On `N` the divergence of every row, formed with the (1,0) derivatives along the frame,
  vanishes. -/
  div : ∀ z ∈ N, ∀ k, ∑ j, dzC (fun w => C w k j) z (e j) = 0

/-- If the entries of a matrix field are continuously differentiable on `N`, then so are the entries
of its cofactor matrix. -/
theorem adjugate_entry_contDiffOn {M : E → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun w => M w i j) N) (k j : Fin m) :
    ContDiffOn ℝ 1 (fun w => (M w).adjugate k j) N := by
  simp only [adjugate_apply, det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i _
  by_cases hij : σ i = j
  · simp [hij, contDiffOn_const]
  · simpa [updateRow_ne hij] using hM (σ i) i

/-- The cofactor matrix of the frame matrix of a closed, continuously differentiable operator field
on an open set is continuously differentiable and divergence free. -/
theorem isCofactorField_adjugate (hN : IsOpen N) (hT : ContDiffOn ℝ 1 T N)
    (hc : IsClassicallyClosed N T) (e : Fin m → E) :
    IsCofactorField N e (fun z => (frameMatrix e (T z)).adjugate) := by
  have hs := frameMatrix_entry_contDiffOn hT e
  refine ⟨adjugate_entry_contDiffOn hs, ?_⟩
  intro z hz k
  have hd (i j : Fin m) : DifferentiableAt ℝ (fun w => frameMatrix e (T w) i j) z :=
    ((hs i j).differentiableOn (by norm_num) z hz).differentiableAt (hN.mem_nhds hz)
  simp only [dzC_adjugate hd]
  exact cofactor_divergence (frameMatrix e (T z))
    (fun j i b => dzC (fun w => frameMatrix e (T w) i b) z (e j))
    (fun i j b => dzC_frameMatrix_symm hN hT hc e hz i j b) (Pi.single k 1)

/-- A finite linear combination, with constant complex coefficients, of divergence free matrix
fields on an open set is divergence free. -/
theorem IsCofactorField.sum {ι : Type*} [Fintype ι] (hN : IsOpen N) {e : Fin m → E}
    {C : ι → E → Matrix (Fin m) (Fin m) ℂ} (h : ∀ i, IsCofactorField N e (C i)) (c : ι → ℂ) :
    IsCofactorField N e (fun z => ∑ i, c i • C i z) := by
  constructor
  · intro k j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul ((h i).smooth k j)
  · intro z hz k
    have hd (i : ι) (j : Fin m) : DifferentiableAt ℝ (fun w => C i w k j) z :=
      (((h i).smooth k j).differentiableOn (by norm_num) z hz).differentiableAt (hN.mem_nhds hz)
    have he (j : Fin m) : dzC (fun w => (∑ i, c i • C i w) k j) z (e j) =
        ∑ i, c i * dzC (fun w => C i w k j) z (e j) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      unfold dzC
      rw [fderiv_fun_sum (fun i _ => (hd i j).const_mul (c i))]
      simp only [fderiv_const_mul (hd _ j), _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (h _).div z hz k, mul_zero, Finset.sum_const_zero]

/-- If two operator fields `A` and `B` are closed and continuously differentiable on an open set,
then `A + s B` is closed there for every real number `s`. -/
theorem IsClassicallyClosed.line (hN : IsOpen N) {A B : E → E →L[ℂ] E}
    (hA : ContDiffOn ℝ 1 A N) (hB : ContDiffOn ℝ 1 B N)
    (h1 : IsClassicallyClosed N A) (h2 : IsClassicallyClosed N B) (s : ℝ) :
    IsClassicallyClosed N (fun z => A z + s • B z) := by
  intro z hz v w t
  have he (a b : E) : (fun x => realTwoForm (A x + s • B x) a b) =
      fun x => realTwoForm (A x) a b + s * realTwoForm (B x) a b := by
    funext x
    simp [realTwoForm, inner_add_right, ← Complex.coe_smul, inner_smul_right]
    ring
  have hd {F : E → E →L[ℂ] E} (hF : ContDiffOn ℝ 1 F N) (a b : E) :
      DifferentiableAt ℝ (fun x => realTwoForm (F x) a b) z :=
    ((realTwoForm_contDiffOn hF a b).differentiableOn (by norm_num) z hz).differentiableAt
      (hN.mem_nhds hz)
  have hf (a b c : E) : fderiv ℝ (fun x => realTwoForm (A x + s • B x) a b) z c =
      fderiv ℝ (fun x => realTwoForm (A x) a b) z c +
        s * fderiv ℝ (fun x => realTwoForm (B x) a b) z c := by
    rw [he, fderiv_fun_add (hd hA a b) ((hd hB a b).const_mul s), fderiv_const_mul (hd hB a b)]
    simp
  rw [hf, hf, hf]
  linear_combination h1 z hz v w t + s * h2 z hz v w t

/-- The first variation of the cofactor matrix is again divergence free. -/
theorem isCofactorField_mixAdj (hN : IsOpen N) {A B : E → E →L[ℂ] E}
    (hA : ContDiffOn ℝ 1 A N) (hB : ContDiffOn ℝ 1 B N)
    (h1 : IsClassicallyClosed N A) (h2 : IsClassicallyClosed N B) (e : Fin m → E) :
    IsCofactorField N e (fun z => mixAdj (frameMatrix e (A z)) (frameMatrix e (B z))) := by
  unfold mixAdj
  apply IsCofactorField.sum hN
  intro i
  simp only [← frameMatrix_line]
  have hL : ContDiffOn ℝ 1 (fun z => A z + ((i : ℕ) : ℝ) • B z) N :=
    hA.add (hB.const_smul (((i : ℕ) : ℝ)))
  exact isCofactorField_adjugate hN hL (h1.line hN hA hB h2 _) e

variable [FiniteDimensional ℂ E]

/-- Mixed second derivatives of a smooth real function. -/
theorem dzC_grad {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (e : Fin m → E) (z : E) (j k : Fin m) :
    dzC (fun w => conj (frameGrad e g w k)) z (e j) =
      frameMatrix e (smoothLeviField g z) j k := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.of_le (by simp) : ContDiff ℝ 2 g).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) z
  have ha (a : E) : HasFDerivAt (fun w => fderiv ℝ g w a)
      ((fderiv ℝ (fderiv ℝ g) z).flip a) z := by
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const a z)
    simpa using this
  have hF : HasFDerivAt (fun w => conj (frameGrad e g w k))
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ g) z).flip (e k)) +
        Complex.I • Complex.ofRealCLM.comp
          ((fderiv ℝ (fderiv ℝ g) z).flip (Complex.I • e k)))) z := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (ha (e k))
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z (ha (Complex.I • e k))).const_mul Complex.I
    have h := (h1.add h2).const_mul ((2 : ℂ)⁻¹)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    simp [frameGrad, dzPart, div_eq_mul_inv, h2]
    ring
  have hsym (a b : E) : fderiv ℝ (fderiv ℝ g) z a b = fderiv ℝ (fderiv ℝ g) z b a :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)) a b
  unfold dzC
  rw [hF.fderiv, frameMatrix_apply, (smoothLeviField_spec hg).2.2.2,
    (smoothLeviField_spec hg).2.2.2, smul_smul, Complex.I_mul_I]
  apply Complex.ext
  · simp
    rw [hsym (e j) (e k)]
    ring
  · simp
    rw [hsym (e k) (Complex.I • e j)]
    ring

end KahlerExtension
