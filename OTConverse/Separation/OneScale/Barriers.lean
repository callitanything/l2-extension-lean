module

public import OTConverse.Separation.OneScale.PolynomialLine
public import OTConverse.Separation.OneScale.FiniteSections
public import Mathlib.Data.Fin.VecNotation

/-!
# Polynomial barriers with finite line sections

The exceptional set is a finite union of real-part zero sets on the unit sphere. The
perturbation forces each restriction to a complex line to be a nonconstant polynomial of
uniformly bounded degree.
-/

@[expose] public section

noncomputable section

open Set Metric Polynomial Finset
open scoped BigOperators Classical ContDiff

namespace OTConverse

/-- The four rotations used to bound the real and imaginary parts. -/
def barrierPhase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

/-- Each of the four rotations is nonzero and has norm one. -/
theorem barrierPhase_spec (i : Fin 4) : barrierPhase i ≠ 0 ∧ ‖barrierPhase i‖ = 1 := by
  fin_cases i <;> simp [barrierPhase]

/-- The polynomial added to each coordinate. -/
def barrierPerturbation {n : ℕ} (a : ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  a * ∑ j : Fin n, (z j) ^ (j.val + 2)

/-- The coordinate polynomials after the common perturbation. -/
def barrierCoordinate {n : ℕ} (a : ℂ) (l : Fin n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  z l + barrierPerturbation a z

/-- The rotated barrier whose real zero set is a strip axis. -/
def barrierSigma {n : ℕ} (a : ℂ) (b : ℝ) (i : Fin n × Fin 4)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  barrierPhase i.2 * barrierCoordinate a i.1 z - (b : ℂ)

/-- Each barrier is a complex polynomial map. -/
theorem barrierSigma_differentiable {n : ℕ} (a : ℂ) (b : ℝ) (i : Fin n × Fin 4) :
    Differentiable ℂ (barrierSigma a b i) := by
  have hp : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) => barrierPerturbation a z) := by
    unfold barrierPerturbation
    apply Differentiable.const_mul
    apply Differentiable.fun_sum
    intro j _
    exact (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.pow _
  unfold barrierSigma barrierCoordinate
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i.1).differentiable.add hp).const_mul _ |>.sub_const _

/-- Each barrier is infinitely differentiable over the reals. -/
theorem barrierSigma_smooth {n : ℕ} (a : ℂ) (b : ℝ) (i : Fin n × Fin 4) :
    ContDiff ℝ ∞ (barrierSigma a b i) := by
  have hp : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) => barrierPerturbation a z) := by
    unfold barrierPerturbation
    apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro j _
    exact ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.pow _
  unfold barrierSigma barrierCoordinate
  have hproj := ((EuclideanSpace.proj (𝕜 := ℂ) i.1).restrictScalars ℝ).contDiff (n := ∞)
  exact (contDiff_const.mul (hproj.add hp)).sub contDiff_const

/-- On every complex line each barrier is a nonconstant polynomial of degree at most `n + 1`. -/
theorem barrierSigma_line {n : ℕ} (a : ℂ) (ha : a ≠ 0) (b : ℝ)
    (x v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0) (i : Fin n × Fin 4) :
    ∃ p : ℂ[X], 0 < p.natDegree ∧ p.natDegree ≤ n + 1 ∧
      ∀ t, barrierSigma a b i (x + t • v) = p.eval t := by
  have hv' : ∃ j : Fin n, v j ≠ 0 := by
    by_contra h
    apply hv
    ext j
    simp only [not_exists, not_not] at h
    simpa using h j
  let p := lineBarrierPolynomial a (fun j => x j) (fun j => v j) i.1
  let r : ℂ[X] := C (barrierPhase i.2) * p - C (b : ℂ)
  have hd := lineBarrierPolynomial_degree a ha (fun j => x j) (fun j => v j) i.1 hv'
  have hr : r.natDegree = p.natDegree := by
    dsimp [r]
    rw [natDegree_sub_C, natDegree_C_mul (barrierPhase_spec i.2).1]
  refine ⟨r, by simpa [hr] using hd.1, by simpa [hr] using hd.2, ?_⟩
  intro t
  simp only [r, eval_sub, eval_mul, eval_C, p, lineBarrierPolynomial_eval,
    barrierSigma, barrierCoordinate, barrierPerturbation]
  congr 2

/-- The compact set where the barriers meet the unit sphere. -/
def barrierSet {n : ℕ} (a : ℂ) (b : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  sphere 0 1 ∩ {z | ∃ i : Fin n × Fin 4, (barrierSigma a b i z).re = 0}

/-- The barrier set is compact. -/
theorem barrierSet_compact {n : ℕ} (a : ℂ) (b : ℝ) : IsCompact (barrierSet (n := n) a b) := by
  apply (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).inter_right
  have he : {z | ∃ i : Fin n × Fin 4, (barrierSigma a b i z).re = 0} =
      ⋃ i : Fin n × Fin 4, {z | (barrierSigma a b i z).re = 0} := by ext; simp
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  exact isClosed_eq (Complex.continuous_re.comp (barrierSigma_smooth a b i).continuous) continuous_const

/-- Every complex line meets the compact barrier set in at most `8 n (n + 1)` points. -/
theorem barrierSet_finite_sections {n : ℕ} (a : ℂ) (ha : a ≠ 0) (b : ℝ) :
    ∀ x v : EuclideanSpace ℂ (Fin n), v ≠ 0 →
      ∃ s : Finset ℂ, s.card ≤ 8 * n * (n + 1) ∧
        ∀ t, x + t • v ∈ barrierSet a b → t ∈ s := by
  intro x v hv
  obtain ⟨s, hs, hm⟩ := polynomial_barriers_finite_sections (barrierSigma a b) (n + 1)
    (fun x v hv i => barrierSigma_line a ha b x v hv i) x v hv
  refine ⟨s, ?_, ?_⟩
  · simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
  · intro t ht
    apply hm t
    · simpa [mem_sphere, dist_zero_right] using ht.1
    · exact ht.2

end OTConverse
