module

public import KahlerExtension.Cutoffs.DirichletIntegral.DerivativeError
public import KahlerExtension.Cutoffs.DirichletIntegral.Vanishing
public import KahlerExtension.Foundations.Levi.Levi

/-!
# A vanishing second derivative pairing

Apply the estimate of Lemma 3.4(b) to each first derivative of
the difference between the test with a cutoff and the test itself.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {g u : E → ℝ} {v : E} {C : ℝ} {χ : ℕ → E → ℝ}

/-- Assume a directional bound for u on the open set N in the direction v. For a C² function g
with compact support in N and an energy cutoff sequence χₙ, the pairings of u with the second
derivative of χₙ g - g in the direction v tend to zero. -/
theorem DirectionalBound.second_error (h : DirectionalBound N u v C)
    (hN : IsOpen N) (hχ : IsEnergyCutoffSequence D N χ)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ N) :
    Tendsto (fun n => ∫ z, u z * secondReal (χ n * g - g) z v ∂complexVolume E)
      atTop (𝓝 0) := by
  let e : ℕ → E → ℝ := fun n => χ n * g - g
  let k : ℕ → E → ℝ := fun n z => fderiv ℝ (e n) z v
  have he (n : ℕ) : ContDiff ℝ 2 (e n) := by
    dsimp [e]
    exact (((hχ.1 n).1.of_le (by simp)).mul hg).sub hg
  have hec (n : ℕ) : HasCompactSupport (e n) := by
    dsimp [e]
    exact hgc.mul_left.sub hgc
  have hes (n : ℕ) : tsupport (e n) ⊆ tsupport g := by
    dsimp [e]
    apply (tsupport_sub (χ n * g) g).trans
    exact union_subset tsupport_mul_subset_right Subset.rfl
  have hk (n : ℕ) : ContDiff ℝ 1 (k n) ∧ HasCompactSupport (k n) ∧ tsupport (k n) ⊆ N := by
    refine ⟨?_, (hec n).fderiv_apply ℝ v, ?_⟩
    · exact ((he n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    · exact (tsupport_fderiv_apply_subset ℝ v).trans ((hes n).trans hs)
  have hlim : Tendsto (fun n => ∫ z, k n z ^ 2 ∂complexVolume E) atTop (𝓝 0) :=
    hχ.deriv_error hN (hg.of_le (by norm_num)) hgc hs v
  have hh := h.tendsto_zero hk hlim
  have heq (n : ℕ) (z : E) : fderiv ℝ (k n) z v = secondReal (e n) z v := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (e n)) z :=
      ((he n).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    dsimp [k, secondReal]
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp
  simpa only [heq] using hh

end KahlerExtension
