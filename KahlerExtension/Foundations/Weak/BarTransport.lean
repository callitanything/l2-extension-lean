module

public import KahlerExtension.Foundations.Weak.Bar
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# The Cauchy–Riemann operator under affine maps and in coordinates

`barD` is twice the antiholomorphic derivative of the vendored TauCeti library.
The transports here connect the solvers of the vendored libraries, which are stated on
coordinate spaces, with `barD` on a complex inner product space.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The antiholomorphic derivative of TauCeti is half of `barD`. -/
theorem conjWirtingerDeriv_eq_half_barD (g : E → ℂ) (x v : E) :
    TauCeti.conjWirtingerDeriv g x v = barD g x v / 2 := by
  rw [TauCeti.conjWirtingerDeriv_apply]
  simp only [barD, smul_eq_mul]
  ring

/-- A conjugate linear functional on coordinates is determined by the basis vectors. -/
theorem conjLinear_ext_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : (ι → ℂ) →L⋆[ℂ] ℂ} (h : ∀ j, S (Pi.single j 1) = T (Pi.single j 1)) : S = T := by
  ext ζ
  have hζ : ζ = ∑ j, ζ j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hζ, map_sum, map_sum]
  simp [h]

/-- The chain rule for `barD` under a complex affine substitution `y ↦ a + L y`: the direction `v`
is replaced by `L v`. -/
theorem barD_comp_affine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {g : W → ℂ} (a : W) (L : V →L[ℂ] W) (x v : V)
    (hg : DifferentiableAt ℝ g (a + L x)) :
    barD (fun y => g (a + L y)) x v = barD g (a + L x) (L v) := by
  have hL : HasFDerivAt (fun y => a + L y) (L.restrictScalars ℝ) x :=
    ((L.restrictScalars ℝ).hasFDerivAt (x := x)).const_add a
  have h : fderiv ℝ (fun y => g (a + L y)) x = (fderiv ℝ g (a + L x)).comp (L.restrictScalars ℝ) :=
    (hg.hasFDerivAt.comp x hL).fderiv
  simp [barD, h]

/-- `barD` is natural under complex linear substitutions, which are the case `a = 0` of
`barD_comp_affine`. -/
theorem barD_comp_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : E → ℂ}
    (L : V →L[ℂ] E) (x v : V) (hg : DifferentiableAt ℝ g (L x)) :
    barD (fun y => g (L y)) x v = barD g (L x) (L v) := by
  simpa using barD_comp_affine 0 L x v (by simpa using hg)

/-- A conjugate linear map on coordinates is determined by the basis vectors. -/
theorem conjLinear_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℂ) →L⋆[ℂ] ℂ) (ζ : ι → ℂ) :
    A ζ = ∑ j, conj (ζ j) * A (Pi.single j 1) := by
  have h : ζ = ∑ j, ζ j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  simp

end KahlerExtension
