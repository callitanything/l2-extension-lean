module

public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Normalizing a smooth pole

Subtract the upper bound and divide by a positive scalar in Lemma 6.1.
The normalized correction is nonpositive on the given compact set.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S K : Set E} {ψ : E → EReal} {M : ℝ}

/-- Let f be smooth, with f ≤ M, f ≥ ψ at finite values of ψ, and nonnegative Levi form on `S`, and
let f ≤ M - 2b on `K` with b > 0. There is a smooth function w that is nonpositive with nonnegative
Levi form on `S`, is at least (ψ - M)/b there at finite values of ψ, and is less than -1 on `K`. -/
theorem normalize_regularization {f : E → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z ∈ S, f z ≤ M ∧ (ψ z ≠ ⊥ → (ψ z).toReal ≤ f z) ∧
      ∀ v, 0 ≤ leviValue f z v)
    (hk : ∀ z ∈ K, f z ≤ M - 2 * b) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      (∀ z ∈ S, w z ≤ 0 ∧ (ψ z ≠ ⊥ → ((ψ z).toReal - M) / b ≤ w z) ∧
        ∀ v, 0 ≤ leviValue w z v) ∧
      (∀ z ∈ K, w z < -1) := by
  let w : E → ℝ := fun z => b⁻¹ * (f z + -M)
  have hw : ContDiff ℝ ∞ w := by
    dsimp [w]
    exact contDiff_const.mul (hf.add contDiff_const)
  refine ⟨w, hw, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzM, hzψ, hzlevi⟩ := hs z hz
    refine ⟨?_, ?_, ?_⟩
    · dsimp [w]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hb.le) (by linarith)
    · intro hψ
      have hh := hzψ hψ
      dsimp [w]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hb.le)
    · intro v
      dsimp [w]
      rw [leviValue_const_mul b⁻¹ ((hf.of_le (by simp)).contDiffAt.add contDiffAt_const),
        leviValue_add (hf.of_le (by simp)).contDiffAt contDiffAt_const,
        leviValue_const, add_zero]
      exact mul_nonneg (inv_nonneg.mpr hb.le) (hzlevi v)
  · intro z hz
    have hh := hk z hz
    dsimp [w]
    have hm : f z + -M ≤ -2 * b := by linarith
    have hi := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hb.le)
    have hid : b⁻¹ * (-2 * b) = -2 := by field_simp
    rw [hid] at hi
    linarith

end KahlerExtension
