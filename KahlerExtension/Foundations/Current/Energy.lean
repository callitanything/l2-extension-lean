module

public import KahlerExtension.Foundations.Current.Form
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# The trace constant in the Dirichlet estimate

The gradient estimate in Lemma 3.1(b) of the manuscript. For the application, b is a complex
orthonormal basis and q is the Hermitian quadratic form of the restricted
metric. The sum of the squared real derivatives in b and i b is the squared
Euclidean gradient norm in these coordinates. The corresponding trace
density uses the factor 2^m (m-1)! of the manuscript.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

/-- The sum over the vectors `b j` of the squares of the two real derivatives of f at `x` in the
directions `b j` and `i b j`. -/
def dirichletDensity (b : Fin m → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ j, ((fderiv ℝ f x (b j)) ^ 2 + (fderiv ℝ f x (I • b j)) ^ 2)

/-- The sum of the values `q x (b j)`, multiplied by the factor 2^m (m-1)!. For `m = 0` the sum is
empty and the density is zero. -/
def traceDensity (b : Fin m → E) (q : E → E → ℝ) (x : E) : ℝ :=
  2 ^ m * ((m - 1).factorial : ℝ) * ∑ j, q x (b j)

/-- The constant 2 / (2^m (m-1)!), with (m-1)! read as 1 for `m = 0`. -/
def dirichletConstant (m : ℕ) : ℝ := 2 / (2 ^ m * ((m - 1).factorial : ℝ))

/-- The product of `dirichletConstant m` with the factor 2^m (m-1)! of `traceDensity` is 2. -/
theorem dirichletConstant_mul (m : ℕ) :
    dirichletConstant m * (2 ^ m * ((m - 1).factorial : ℝ)) = 2 := by
  unfold dirichletConstant
  have h : (2 : ℝ) ^ m * ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

section

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S]

/-- The operator field `A` has finite local trace mass from `X` up to the points of `Y`: every point
of `Y` in the closure of `X` has an open neighborhood `B` such that the integral over `B ∩ X` of the
positive part of the trace density of the form of `A` in the basis `b` is finite. Nothing is
required at the points of `Y` outside the closure of `X`. -/
def HasLocalTraceMass (ν : Measure S) (X Y : Set S) (b : OrthonormalBasis (Fin m) ℂ S)
    (A : S → S →L[ℂ] S) : Prop :=
  ∀ x ∈ Y ∩ closure X, ∃ B, IsOpen B ∧ x ∈ B ∧
    (∫⁻ z in B ∩ X, ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂ν) < ∞

end

end KahlerExtension
