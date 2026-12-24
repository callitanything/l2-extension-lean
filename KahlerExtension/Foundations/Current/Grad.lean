module

public import KahlerExtension.Foundations.Current.Energy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# From complex frame coordinates to Euclidean Dirichlet energy

In the normalization of equation (2.3) of the manuscript, the Euclidean
gradient is taken for the underlying real Hilbert space. Each complex
coordinate of that gradient accounts for two squared real derivatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ}

/-- The real gradient for the real part of the given Hermitian product. -/
def realGradient (f : E → ℝ) (x : E) : E :=
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  gradient f x

/-- In an orthonormal complex basis `dirichletDensity` is the squared norm of the real gradient of
f. -/
theorem dirichletDensity_eq_norm_sq (b : OrthonormalBasis (Fin m) ℂ E)
    (f : E → ℝ) (x : E) :
    dirichletDensity b f x = ‖realGradient f x‖ ^ 2 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hd (v : E) : fderiv ℝ f x v = (⟪realGradient f x, v⟫_ℂ).re := by
    rw [← inner_gradient_left, real_inner_eq_re_inner ℂ]
    rfl
  unfold dirichletDensity
  calc
    _ = ∑ j, ‖⟪realGradient f x, b j⟫_ℂ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hd, hd, inner_smul_right]
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
      ring
    _ = _ := b.sum_sq_norm_inner_left _

end KahlerExtension
