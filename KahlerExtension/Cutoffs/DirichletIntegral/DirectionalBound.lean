module

public import KahlerExtension.Cutoffs.DirichletIntegral.DualDirection
public import KahlerExtension.Cutoffs.DirichletIntegral.Saturation

/-!
# Quadratic bounds for bounded contractions

For Lemma 3.4(b), make the dependence on the scalar contraction
explicit. Dilating the test gives a bound with arbitrarily small
constant term.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N : Set E} {g u : E → ℝ} {v : E} {C : ℝ}

/-- One uniform quadratic bound on directional pairings of compact
tests. The cost is kept explicit for use with bounded contractions. -/
def DirectionalBound (N : Set E) (u : E → ℝ) (v : E) (C : ℝ) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ N →
    Integrable (fun z => u z * fderiv ℝ g z v) (complexVolume E) ∧
    |∫ z, u z * fderiv ℝ g z v ∂complexVolume E| ≤ C * (1 + ∫ z, g z ^ 2 ∂complexVolume E)

/-- A dual bound for u in the direction v on N gives, with one constant C ≥ 0 independent of n,
the directional bound for all saturations of u. -/
theorem HasDualBound.saturations (h : HasDualBound N u v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, DirectionalBound N (saturation n ∘ u) v C := by
  obtain ⟨C, hC, hh⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n g hg hgc hgs
  exact hh (saturation n) (saturation_smooth n) (saturation_deriv n) g hg hgc hgs

/-- Rescaled form of a directional bound. For every t > 0 the pairing of u with ∂ᵥ g is at most C
(1/t + t ∫ g²) in absolute value, for g of class C¹ with compact support in N. -/
theorem DirectionalBound.scaled (h : DirectionalBound N u v C)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ N) {t : ℝ} (ht : 0 < t) :
    |∫ z, u z * fderiv ℝ g z v ∂complexVolume E| ≤ C * (t⁻¹ + t * ∫ z, g z ^ 2 ∂complexVolume E) := by
  let G : E → ℝ := fun z => t * g z
  have hG : ContDiff ℝ 1 G := contDiff_const.mul hg
  have hGc : HasCompactSupport G := by
    change HasCompactSupport ((fun _ : E => t) * g)
    exact hgc.mul_left
  have hGs : tsupport G ⊆ N := by
    change tsupport ((fun _ : E => t) * g) ⊆ N
    exact tsupport_mul_subset_right.trans hs
  have hderiv (z : E) : fderiv ℝ G z v = t * fderiv ℝ g z v := by
    have he := fderiv_const_mul (hg.differentiable (by norm_num) z) t
    simpa [G, smul_eq_mul] using congrFun (congrArg DFunLike.coe he) v
  have hpair : (fun z => u z * fderiv ℝ G z v) =
      fun z => t * (u z * fderiv ℝ g z v) := by
    funext z
    rw [hderiv]
    ring
  have hsq : (fun z => G z ^ 2) = fun z => t ^ 2 * g z ^ 2 := by
    funext z
    dsimp [G]
    ring
  have hh := (h G hG hGc hGs).2
  rw [hpair, integral_const_mul, abs_mul, abs_of_pos ht, hsq, integral_const_mul] at hh
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hh' := mul_le_mul_of_nonneg_left hh htinv.le
  have he : t⁻¹ * (t * |∫ z, u z * fderiv ℝ g z v ∂complexVolume E|) =
      |∫ z, u z * fderiv ℝ g z v ∂complexVolume E| := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul]
  rw [he] at hh'
  convert hh' using 1; field_simp

end KahlerExtension
