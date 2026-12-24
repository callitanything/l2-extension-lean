module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cofactors of positive semidefinite matrices

Algebra behind the Monge-Ampere density of an arbitrary dimension: the
derivative of a determinant, the antisymmetry which makes the cofactor
matrix of a closed form divergence free, positivity of the cofactor matrix
and of its first variation, and interpolation in one real parameter.
-/

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder

namespace KahlerExtension

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the determinant of a differentiable matrix function of one real variable is
the sum, over the rows, of the determinants in which this row is replaced by its derivative. -/
theorem hasDerivAt_det {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) s) :
    HasDerivAt (fun t => (M t).det) (∑ i, ((M s).updateRow i (M' i)).det) s := by
  have h1 : HasDerivAt (fun t => (M t).det)
      (∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) *
        ∑ i, (∏ j ∈ univ.erase i, M s j (σ j)) • M' i (σ i)) s := by
    simp only [← det_transpose (M _), det_apply', transpose_apply]
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.const_mul
    exact HasDerivAt.fun_finsetProd (fun i _ => h i (σ i))
  convert h1 using 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← det_transpose, det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), smul_eq_mul, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [updateRow_ne (ne_of_mem_erase hj)]
  · simp

/-- The sum, over the rows, of the determinants of `A` with this row replaced by the row of `T` is
the trace of the cofactor matrix of `A` times `T`. -/
theorem sum_det_updateRow (A T : Matrix n n ℂ) :
    ∑ i, (A.updateRow i (T i)).det = (A.adjugate * T).trace := by
  rw [trace_mul_comm]
  simp only [trace, diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (cramer_eq_adjugate_mulVec Aᵀ (T i)) i
  rw [cramer_apply, updateCol_transpose, det_transpose] at h
  rw [h, ← adjugate_transpose]
  simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]

/-- The function t ↦ a + tb of a real variable `t` with complex `a` and `b` has derivative `b`. -/
theorem hasDerivAt_ofReal_line (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b s := by
  have h : HasDerivAt (fun z : ℂ => a + z * b) b (s : ℂ) := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const b).const_add a
  exact h.comp_ofReal

/-- The derivative at `s` of the determinant of A + tT in the real variable `t` is the trace of the
cofactor matrix of A + sT times `T`. -/
theorem hasDerivAt_det_line (A T : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (A + (t : ℂ) • T).det)
      (((A + (s : ℂ) • T).adjugate * T).trace) s := by
  rw [← sum_det_updateRow]
  apply hasDerivAt_det
  intro i j
  simpa using hasDerivAt_ofReal_line (A i j) (T i j) s

/-- Pairs of rows cancel when the inserted rows are symmetric in the two indices. -/
theorem cofactor_divergence (A : Matrix n n ℂ) (N : n → n → n → ℂ)
    (hs : ∀ i j k, N i j k = N j i k) (e : n → ℂ) :
    ∑ j, ∑ i, ((A.updateRow j e).updateRow i (if i = j then 0 else N j i)).det = 0 := by
  set F : n → n → ℂ := fun j i =>
    ((A.updateRow j e).updateRow i (if i = j then 0 else N j i)).det with hF
  have hanti (i j : n) : F i j = - F j i := by
    by_cases hij : i = j
    · subst hij
      have : F i i = 0 := by
        apply det_eq_zero_of_row_eq_zero i
        intro k
        simp
      simp [this]
    · have hsw := det_permute (Equiv.swap i j) (((A.updateRow j e).updateRow i (N j i)))
      have he : ((A.updateRow j e).updateRow i (N j i)).submatrix (Equiv.swap i j) id =
          (A.updateRow i e).updateRow j (N i j) := by
        ext a b
        by_cases hai : a = i
        · subst hai
          simp [updateRow_apply, hij, Ne.symm hij]
        · by_cases haj : a = j
          · subst haj
            simp [updateRow_apply, hs a i b]
          · simp [updateRow_apply, Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
      rw [he, Equiv.Perm.sign_swap hij] at hsw
      simp only [hF, hij, Ne.symm hij, ite_false]
      simpa using hsw
  have h := Finset.sum_comm (s := univ) (t := univ) (f := F)
  have h2 : ∑ j, ∑ i, F j i = - ∑ j, ∑ i, F j i := by
    conv_rhs => rw [h]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact hanti i j
  exact self_eq_neg.mp h2

/-! ### Positivity -/

/-- The trace of the product of two positive semidefinite matrices is a nonnegative real number, in
the order of ℂ. -/
theorem PosSemidef.trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same C).trace_nonneg

/-- If `A` and `C - B` are positive semidefinite, then the real part of the trace of `A B` is at
most that of `A C`. -/
theorem trace_mul_le {A B C : Matrix n n ℂ} (hA : A.PosSemidef) (h : (C - B).PosSemidef) :
    ((A * B).trace).re ≤ ((A * C).trace).re := by
  have := (Complex.le_def.mp (PosSemidef.trace_mul_nonneg_of_posSemidef hA h)).1
  rw [mul_sub, trace_sub] at this
  simpa using this

/-- The cofactor matrix of `1 + P` exceeds the identity. -/
theorem adjugate_one_add {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ((1 + P).adjugate - 1).PosSemidef := by
  classical
  let U : Matrix n n ℂ := (hP.1.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℝ := hP.1.eigenvalues
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hsp : P = U * diagonal (fun i => (d i : ℂ)) * star U := by
    have := hP.1.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have h1 : 1 + P = U * diagonal (fun i => (1 + d i : ℂ)) * star U := by
    have hd : diagonal (fun i => (1 + d i : ℂ)) = 1 + diagonal (fun i => (d i : ℂ)) := by
      rw [← diagonal_one, diagonal_add]
    rw [hd, mul_add, add_mul, mul_one, hU1, ← hsp]
  have hdet : U.det * (star U).det = 1 := by rw [← det_mul, hU1, det_one]
  have hadjU : (star U).adjugate = (star U).det • U := by
    have h := adjugate_mul (star U)
    calc (star U).adjugate = (star U).adjugate * (star U * U) := by rw [hU2, mul_one]
      _ = _ := by rw [← mul_assoc, h]; simp
  have hadjU' : U.adjugate = U.det • star U := by
    have h := adjugate_mul U
    calc U.adjugate = U.adjugate * (U * star U) := by rw [hU1, mul_one]
      _ = _ := by rw [← mul_assoc, h]; simp
  have h2 : (1 + P).adjugate - 1 =
      U * diagonal (fun i => ((∏ j ∈ univ.erase i, (1 + d j) - 1 : ℝ) : ℂ)) * star U := by
    have hd : diagonal (fun i => ((∏ j ∈ univ.erase i, (1 + d j) - 1 : ℝ) : ℂ)) =
        (diagonal (fun i => (1 + d i : ℂ))).adjugate - 1 := by
      rw [adjugate_diagonal, ← diagonal_one, diagonal_sub]
      congr 1
      ext i
      push_cast
      rfl
    rw [hd, mul_sub, sub_mul, mul_one, hU1, h1, adjugate_mul_distrib, adjugate_mul_distrib,
      hadjU, hadjU']
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hdet, one_smul, mul_assoc]
  rw [h2]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  rw [Complex.zero_le_real]
  have : (1 : ℝ) ≤ ∏ j ∈ univ.erase i, (1 + d j) := by
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
    intro j _
    have := hP.eigenvalues_nonneg j
    change (1 : ℝ) ≤ 1 + hP.1.eigenvalues j
    linarith
  linarith

omit [Fintype n] [DecidableEq n] in
/-- The set of positive semidefinite complex matrices is closed. -/
theorem isClosed_posSemidef : IsClosed {A : Matrix n n ℂ | A.PosSemidef} :=
  isClosed_setOfPred_posSemidef

/-- The cofactor matrix is monotone on the positive cone. -/
theorem adjugate_mono {A T : Matrix n n ℂ} (hA : A.PosSemidef) (hT : T.PosSemidef) :
    ((A + T).adjugate - A.adjugate).PosSemidef := by
  have key (B : Matrix n n ℂ) (hB : B.PosDef) :
      ((B + T).adjugate - B.adjugate).PosSemidef := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    have hu : IsUnit C := by
      have : IsUnit (star C * C) := hC ▸ hB.isUnit
      rw [isUnit_iff_isUnit_det] at this ⊢
      rw [det_mul] at this
      exact isUnit_of_mul_isUnit_right this
    have hud := (isUnit_iff_isUnit_det C).mp hu
    have hC1 : C * C⁻¹ = 1 := mul_nonsing_inv C hud
    have hC2 : C⁻¹ * C = 1 := nonsing_inv_mul C hud
    have hC3 : star C * star C⁻¹ = 1 := by rw [← star_mul, hC2, star_one]
    let P := star C⁻¹ * T * C⁻¹
    have hP : P.PosSemidef := hT.conjTranspose_mul_mul_same C⁻¹
    have hT' : T = star C * P * C := by
      calc T = (star C * star C⁻¹) * T * (C⁻¹ * C) := by rw [hC3, hC2]; simp
        _ = _ := by simp only [P, mul_assoc]
    have h1 : B + T = star C * (1 + P) * C := by
      rw [mul_add, add_mul, mul_one, ← hT', ← hC]
    have h2 : (B + T).adjugate - B.adjugate =
        C.adjugate * ((1 + P).adjugate - 1) * star C.adjugate := by
      have hs : star C.adjugate = (star C).adjugate := adjugate_conjTranspose C
      rw [h1, hC, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_mul_distrib, hs]
      noncomm_ring
    rw [h2]
    exact (adjugate_one_add hP).mul_mul_conjTranspose_same _
  have hlim : Tendsto (fun e : ℝ => ((A + (e : ℂ) • (1 : Matrix n n ℂ) + T).adjugate -
      (A + (e : ℂ) • (1 : Matrix n n ℂ)).adjugate)) (𝓝[>] 0)
      (𝓝 ((A + T).adjugate - A.adjugate)) := by
    have hc : Continuous (fun e : ℝ => ((A + (e : ℂ) • (1 : Matrix n n ℂ) + T).adjugate -
      (A + (e : ℂ) • (1 : Matrix n n ℂ)).adjugate)) := by
      fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine isClosed_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  apply key
  have he' : (0 : ℂ) < (e : ℂ) := by simpa using he
  rw [add_comm]
  exact (Matrix.PosDef.one.smul he').add_posSemidef hA

/-- The cofactor matrix of a positive semidefinite matrix is positive semidefinite. The matrix may
be singular. -/
theorem adjugate_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.adjugate.PosSemidef := by
  by_cases hn : Nontrivial n
  · have h := adjugate_mono (A := 0) (T := A) PosSemidef.zero hA
    simpa using h
  · have : Subsingleton n := not_nontrivial_iff_subsingleton.mp hn
    rw [adjugate_subsingleton]
    exact PosSemidef.one

/-! ### Interpolation -/

/-- Values at finitely many integers determine a polynomial of bounded degree. -/
theorem exists_interpolation (N : ℕ) :
    ∃ L : Fin N → ℂ[X], ∀ p : ℂ[X], p.degree < N →
      p = ∑ i : Fin N, C (p.eval (((i : ℕ) : ℝ) : ℂ)) * L i := by
  refine ⟨fun i => Lagrange.basis univ (fun i : Fin N => (((i : ℕ) : ℝ) : ℂ)) i, ?_⟩
  intro p hp
  have hinj : Set.InjOn (fun i : Fin N => (((i : ℕ) : ℝ) : ℂ)) (univ : Finset (Fin N)) := by
    intro i _ j _ h
    simpa [Fin.ext_iff] using h
  have h := Lagrange.eq_interpolate hinj (f := p) (by simpa using hp)
  rwa [Lagrange.interpolate_apply] at h

/-- The polynomial `det (A + X T)`. -/
def detPoly (A T : Matrix n n ℂ) : ℂ[X] :=
  det ((X : ℂ[X]) • T.map C + A.map C)

/-- The value of `detPoly A T` at the complex number `s` is the determinant of A + sT. -/
theorem detPoly_eval (A T : Matrix n n ℂ) (s : ℂ) :
    (detPoly A T).eval s = (A + s • T).det := by
  unfold detPoly
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [mul_comm s, add_comm]

/-- The degree of `detPoly A T` is less than the size of the matrices plus one. -/
theorem detPoly_degree (A T : Matrix n n ℂ) :
    (detPoly A T).degree < ((Fintype.card n + 1 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt degree_le_natDegree ?_
  exact_mod_cast Nat.lt_succ_of_le (natDegree_det_X_add_C_le T A)

/-- The derivative of `detPoly A T` at a real number `s` is the trace of the cofactor matrix of
A + sT times `T`. -/
theorem detPoly_derivative (A T : Matrix n n ℂ) (s : ℝ) :
    (detPoly A T).derivative.eval (s : ℂ) = ((A + (s : ℂ) • T).adjugate * T).trace := by
  have h1 := ((detPoly A T).hasDerivAt (s : ℂ)).comp_ofReal
  have h2 := hasDerivAt_det_line A T s
  simp only [detPoly_eval] at h1
  exact h1.unique h2

/-- Weights which compute the first derivative at zero of polynomials. -/
def derivWeight (N : ℕ) (i : Fin N) : ℂ :=
  (((exists_interpolation N).choose i).derivative).eval 0

/-- For every polynomial of degree less than `N`, the derivative at zero is the sum of its values at
0, …, N - 1 with the weights `derivWeight N`. -/
theorem derivWeight_spec (N : ℕ) (p : ℂ[X]) (hp : p.degree < N) :
    p.derivative.eval 0 = ∑ i : Fin N, derivWeight N i * p.eval (((i : ℕ) : ℝ) : ℂ) := by
  conv_lhs => rw [(exists_interpolation N).choose_spec p hp]
  simp only [derivative_sum, eval_finsetSum, derivWeight]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- The derivative of the cofactor matrix at `A` in the direction `T`,
written as a fixed combination of cofactor matrices. -/
def mixAdj (A T : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i : Fin (Fintype.card n + 1), derivWeight (Fintype.card n + 1) i •
    (A + (((i : ℕ) : ℝ) : ℂ) • T).adjugate

/-- The matrix `mixAdj A T` is the derivative at zero, entry by entry, of the cofactor matrix of
A + sT in the real variable `s`. -/
theorem hasDerivAt_adjugate (A T : Matrix n n ℂ) (k j : n) :
    HasDerivAt (fun s : ℝ => (A + (s : ℂ) • T).adjugate k j) (mixAdj A T k j) 0 := by
  let A' := A.updateRow j (Pi.single k 1)
  let T' := T.updateRow j 0
  have he (s : ℂ) : (A + s • T).adjugate k j = (detPoly A' T').eval s := by
    rw [detPoly_eval, adjugate_apply]
    congr 1
    ext a b
    by_cases h : a = j
    · subst h; simp [A', T']
    · simp [A', T', updateRow_ne h]
  have h1 := ((detPoly A' T').hasDerivAt ((0 : ℝ) : ℂ)).comp_ofReal
  simp only [← he] at h1
  convert h1 using 1
  rw [Complex.ofReal_zero, derivWeight_spec _ _ (detPoly_degree A' T')]
  simp [mixAdj, Matrix.sum_apply, ← he]

/-- The derivative of the cofactor matrix at a positive semidefinite matrix in a positive
semidefinite direction is positive semidefinite. -/
theorem mixAdj_posSemidef {A T : Matrix n n ℂ} (hA : A.PosSemidef) (hT : T.PosSemidef) :
    (mixAdj A T).PosSemidef := by
  have hlim : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) •
      ((A + (s : ℂ) • T).adjugate - A.adjugate)) (𝓝[>] 0) (𝓝 (mixAdj A T)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (hasDerivAt_adjugate A T k j).tendsto_slope_zero_right
    simpa using h
  refine isClosed_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  have h1 : (0 : ℂ) ≤ (s : ℂ) := by simpa using hs0.le
  have h2 : (0 : ℂ) ≤ ((s⁻¹ : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  exact (adjugate_mono hA (hT.smul h1)).smul h2

/-- For matrices of size n, the trace of `mixAdj A T` times `A` is n - 1 times the trace of the
cofactor matrix of `A` times `T`. -/
theorem mixAdj_trace_mul (A T : Matrix n n ℂ) :
    (mixAdj A T * A).trace = ((Fintype.card n : ℂ) - 1) * (A.adjugate * T).trace := by
  have hl : HasDerivAt (fun s : ℝ => ((A + (s : ℂ) • T).adjugate * (A + (s : ℂ) • T)).trace)
      ((mixAdj A T * A).trace + (A.adjugate * T).trace) 0 := by
    have h : HasDerivAt (fun s : ℝ => ∑ i, ∑ j, (A + (s : ℂ) • T).adjugate i j *
        (A + (s : ℂ) • T) j i)
        (∑ i, ∑ j, (mixAdj A T i j * (A + ((0 : ℝ) : ℂ) • T) j i +
          (A + ((0 : ℝ) : ℂ) • T).adjugate i j * T j i)) 0 := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      apply (hasDerivAt_adjugate A T i j).mul
      simpa using hasDerivAt_ofReal_line (A j i) (T j i) 0
    simpa only [trace, diag_apply, Matrix.mul_apply, Finset.sum_add_distrib, Complex.ofReal_zero, zero_smul, add_zero] using h
  have hr : HasDerivAt (fun s : ℝ => ((A + (s : ℂ) • T).adjugate * (A + (s : ℂ) • T)).trace)
      ((Fintype.card n : ℂ) * (A.adjugate * T).trace) 0 := by
    have h := (hasDerivAt_det_line A T 0).const_mul (Fintype.card n : ℂ)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    convert h using 1
    ext s
    rw [adjugate_mul, trace_smul, trace_one, smul_eq_mul, mul_comm]
  have := hl.unique hr
  linear_combination this

/-- The trace of the cofactor matrix is the sum of the principal minors obtained by removing one
index. -/
theorem adjugate_trace {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    A.adjugate.trace = ∑ i : Fin (m + 1), (A.submatrix i.succAbove i.succAbove).det := by
  simp only [trace, diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp [← two_mul]

/-- The trace of `mixAdj A T` is the sum, over the removed index, of the traces of the cofactor
matrix of the principal submatrix of `A` times the principal submatrix of `T`. -/
theorem mixAdj_trace {m : ℕ} (A T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (mixAdj A T).trace = ∑ i : Fin (m + 1),
      ((A.submatrix i.succAbove i.succAbove).adjugate *
        T.submatrix i.succAbove i.succAbove).trace := by
  have hl : HasDerivAt (fun s : ℝ => (A + (s : ℂ) • T).adjugate.trace) (mixAdj A T).trace 0 := by
    simp only [trace, diag_apply]
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_adjugate A T i i
  have hr : HasDerivAt (fun s : ℝ => (A + (s : ℂ) • T).adjugate.trace)
      (∑ i : Fin (m + 1), ((A.submatrix i.succAbove i.succAbove).adjugate *
        T.submatrix i.succAbove i.succAbove).trace) 0 := by
    simp only [adjugate_trace]
    apply HasDerivAt.fun_sum
    intro i _
    have h := hasDerivAt_det_line (A.submatrix i.succAbove i.succAbove)
      (T.submatrix i.succAbove i.succAbove) 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    exact h
  exact hl.unique hr

/-- A determinant is controlled by a value of the form in any single direction. -/
theorem det_le_direction {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ}
    (hc : ((c : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef) (x : n → ℂ) :
    (star x ⬝ᵥ x).re * A.det.re ≤ c ^ (Fintype.card n - 1) * (star x ⬝ᵥ (A *ᵥ x)).re := by
  let d := hA.1.eigenvalues
  have hd0 (i : n) : 0 ≤ d i := hA.eigenvalues_nonneg i
  have hdc (i : n) : d i ≤ c := by
    have h := hc.re_dotProduct_nonneg (hA.1.eigenvectorBasis i)
    have h2 : (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ≠ 0 := by
      intro h0
      have := hA.1.eigenvectorBasis.orthonormal.ne_zero i
      apply this
      ext j
      exact congrFun h0 j
    rw [sub_mulVec, hA.1.mulVec_eigenvectorBasis, smul_mulVec, one_mulVec] at h
    have h3 : 0 < (star (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ⬝ᵥ (hA.1.eigenvectorBasis i)).re := by
      have := dotProduct_star_self_pos_iff.mpr h2
      exact (Complex.lt_def.mp this).1
    simp only [dotProduct_sub, dotProduct_smul, RCLike.re_to_complex, Complex.sub_re] at h
    have h4 : ((c : ℂ) • (star (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ⬝ᵥ
        (hA.1.eigenvectorBasis i)) : ℂ).re = c * (star (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ⬝ᵥ
        (hA.1.eigenvectorBasis i)).re := by simp
    have h5 : ((hA.1.eigenvalues i) • (star (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ⬝ᵥ
        (hA.1.eigenvectorBasis i)) : ℂ).re = d i * (star (⇑(hA.1.eigenvectorBasis i) : n → ℂ) ⬝ᵥ
        (hA.1.eigenvectorBasis i)).re := by simp [d]
    rw [h4, h5] at h
    by_contra hn
    push Not at hn
    nlinarith
  have hdet : A.det.re = ∏ i, d i := by
    rw [hA.1.det_eq_prod_eigenvalues]
    have : (∏ i, ((hA.1.eigenvalues i : ℝ) : ℂ)) = ((∏ i, d i : ℝ) : ℂ) := by push_cast; rfl
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  -- compare with the quadratic form through the matrix `c^(n-1) A - det A`
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hsp : A = U * diagonal (fun i => (d i : ℂ)) * star U := by
    have := hA.1.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have hpsd : (((c ^ (Fintype.card n - 1) : ℝ) : ℂ) • A -
      ((A.det.re : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    have he : ((c ^ (Fintype.card n - 1) : ℝ) : ℂ) • A - ((A.det.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * diagonal (fun i => ((c ^ (Fintype.card n - 1) * d i - A.det.re : ℝ) : ℂ)) * star U := by
      have hd : diagonal (fun i => ((c ^ (Fintype.card n - 1) * d i - A.det.re : ℝ) : ℂ)) =
          ((c ^ (Fintype.card n - 1) : ℝ) : ℂ) • diagonal (fun i => (d i : ℂ)) -
            ((A.det.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hd, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hsp, Matrix.mul_smul,
        Matrix.smul_mul, mul_one, hU1]
    rw [he]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    rw [Complex.zero_le_real, hdet, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have h1 : ∏ j ∈ univ.erase i, d j ≤ c ^ (Fintype.card n - 1) := by
      calc _ ≤ ∏ _j ∈ univ.erase i, c := Finset.prod_le_prod₀ (fun j _ => hd0 j) (fun j _ => hdc j)
        _ = _ := by simp [Finset.card_erase_of_mem]
    nlinarith [hd0 i]
  have h := hpsd.re_dotProduct_nonneg x
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul] at h
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul] at h
  linarith

end KahlerExtension
