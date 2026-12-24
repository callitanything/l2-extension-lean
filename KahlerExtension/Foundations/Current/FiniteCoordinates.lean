module

public import KahlerExtension.Foundations.Current.SmoothExchange
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Reconstruction from finitely many scalar tests

To smooth the zero extension in Theorem 1.2(b), it suffices to
recover its tested coefficients. No estimate of the untested
part of an operator is needed.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

/-- For any family of real linear functionals on a finite-dimensional space there are finitely many
members, and a linear map `L` from their value vectors back to the space, such that `L` applied to
the finite value vector of `x` has the same value as `x` under every functional of the family. The
vector itself need not be recovered. -/
theorem exists_finite_recovery {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (l : ι → X →L[ℝ] ℝ) :
    ∃ (n : ℕ) (j : Fin n → ι) (L : (Fin n → ℝ) →L[ℝ] X),
      ∀ (x : X) (i : ι), l i (L (fun t => l (j t) x)) = l i x := by
  classical
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range l)
  let n := Module.finrank ℝ (Submodule.span ℝ (Set.range l))
  choose j hj using hv
  let A : X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x t => l (j t) x
      map_add' := by intro x y; ext t; simp
      map_smul' := by intro c x; ext t; simp }
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨P, hP⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  let L : (Fin n → ℝ) →ₗ[ℝ] X := R.comp P
  have hAL (x : X) : A (L (A x)) = A x := by
    have hp := LinearMap.congr_fun hP (A.rangeRestrict x)
    have hr := LinearMap.congr_fun hR (A.rangeRestrict x)
    have hp' : P (A x) = A.rangeRestrict x := by simpa using hp
    change A (R (P (A x))) = A x
    rw [hp']
    exact congrArg Subtype.val hr
  refine ⟨n, j, L.toContinuousLinearMap, ?_⟩
  intro x i
  let W : Submodule ℝ (X →L[ℝ] ℝ) :=
    { carrier := {f | f (L (A x)) = f x}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        change f (L (A x)) = f x at hf
        change g (L (A x)) = g x at hg
        simp [hf, hg]
      smul_mem' := by
        intro c f hf
        change f (L (A x)) = f x at hf
        simp [hf] }
  have hvW : Set.range v ⊆ W := by
    rintro f ⟨t, rfl⟩
    change v t (L (A x)) = v t x
    rw [← hj t]
    exact congrFun (hAL x) t
  have hi : l i ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hiW := Submodule.span_le.mpr hvW hi
  exact hiW

end KahlerExtension
