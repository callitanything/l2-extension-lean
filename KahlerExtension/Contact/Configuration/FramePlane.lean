module

public import KahlerExtension.Foundations.Levi.HessianMean
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The plane associated to a positive frame

Rescale the bound in Lemma 5.6 from the unit sphere in
coefficient space. The strict inequality rules out a dependent pair.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E → ℝ} {w v : E}

/-- Suppose that on a nonempty set `U` the Levi form of u is strictly greater than c |·|² at every
combination of w and v whose coefficient pair has norm one. Then w and v span a complex plane of
dimension two, and the lower bound c |·|² holds on the whole plane at every point of `U`. -/
theorem frame_plane {U : Set E} (hU : U.Nonempty) {c : ℝ}
    (hs : ∀ z ∈ U, ∀ t ∈ sphere (0 : ℂ × ℂ) 1,
      c * ‖t.1 • w + t.2 • v‖ ^ 2 < leviValue u z (t.1 • w + t.2 • v)) :
    ∃ P : Submodule ℂ E, Module.finrank ℂ P = 2 ∧ w ∈ P ∧ v ∈ P ∧
      ∀ z ∈ U, ∀ y ∈ P, c * ‖y‖ ^ 2 ≤ leviValue u z y := by
  let A : ℂ × ℂ →ₗ[ℂ] E :=
    { toFun := fun t => t.1 • w + t.2 • v
      map_add' := by intro a b; simp [add_smul, add_add_add_comm]
      map_smul' := by intro a b; simp [smul_add, smul_smul] }
  have hnorm (t : ℂ × ℂ) (ht : t ≠ 0) : ‖t‖⁻¹ • t ∈ sphere (0 : ℂ × ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg t)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
  have hmap (t : ℂ × ℂ) : A (‖t‖⁻¹ • t) = ‖t‖⁻¹ • A t := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hstrict (z : E) (hz : z ∈ U) (t : ℂ × ℂ) (ht : t ≠ 0) :
      c * ‖A t‖ ^ 2 < leviValue u z (A t) := by
    have hh := hs z hz (‖t‖⁻¹ • t) (hnorm t ht)
    change c * ‖A (‖t‖⁻¹ • t)‖ ^ 2 < leviValue u z (A (‖t‖⁻¹ • t)) at hh
    rw [hmap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg t)),
      leviValue_real_smul] at hh
    have hp : 0 < (‖t‖⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr ht))
    nlinarith
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro t ht
    have hzero : A t = 0 := LinearMap.mem_ker.mp ht
    by_contra hn
    obtain ⟨z, hz⟩ := hU
    have hh := hstrict z hz t hn
    simp [hzero, leviValue, secondReal] at hh
  refine ⟨A.range, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
    simp
  · exact ⟨(1, 0), by simp [A]⟩
  · exact ⟨(0, 1), by simp [A]⟩
  · intro z hz y hy
    obtain ⟨t, rfl⟩ := hy
    by_cases ht : t = 0
    · subst t
      simp [leviValue, secondReal]
    · exact (hstrict z hz t ht).le

end KahlerExtension
