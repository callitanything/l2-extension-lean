module

public import OTConverse.Separation.OneScale.CircleZeros
public import KahlerExtension.Foundations.Levi.LeviNorm

/-!
# Intersections of complex lines with a sphere

A line cuts the unit sphere in a circle, a point, or the empty set. In the circle case the
zero count for the real part of a polynomial bounds the size of each barrier section.
-/

public section

noncomputable section

open Polynomial Set
open scoped InnerProductSpace Classical

namespace OTConverse

/-- The squared norm on a complex line is a positive multiple of a squared distance
from a fixed complex number, plus a constant. -/
theorem complex_line_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x v : E) (hv : v ≠ 0) :
    ∃ c : ℂ, ∃ A : ℝ, ∀ t : ℂ, ‖x + t • v‖ ^ 2 = A + ‖v‖ ^ 2 * ‖t + c‖ ^ 2 := by
  let c : ℂ := ⟪v, x⟫_ℂ / ⟪v, v⟫_ℂ
  let y : E := x - c • v
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have hy : ⟪v, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, c, div_mul_cancel₀ _ hvv, sub_self]
  have hy' (t : ℂ) : ⟪y, t • v⟫_ℂ = 0 := by
    simp [inner_smul_right, inner_eq_zero_symm.mpr hy]
  refine ⟨c, ‖y‖ ^ 2, ?_⟩
  intro t
  have he : x + t • v = y + (t + c) • v := by
    dsimp [y]
    rw [add_smul]
    abel
  rw [he]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y ((t + c) • v) (hy' _)
  rw [norm_smul] at h
  nlinarith

/-- A polynomial whose restriction to a complex line has positive degree has at most
`2 * degree` points on the unit sphere where its real part vanishes. -/
theorem line_sphere_polynomial_zeros {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x v : E) (hv : v ≠ 0) (p : ℂ[X]) (hp : 0 < p.natDegree) :
    ∃ s : Finset ℂ, s.card ≤ 2 * p.natDegree ∧
      ∀ t : ℂ, ‖x + t • v‖ = 1 → (p.eval t).re = 0 → t ∈ s := by
  obtain ⟨c, A, hnorm⟩ := complex_line_norm_sq x v hv
  by_cases he : ∃ t : ℂ, ‖x + t • v‖ = 1
  · obtain ⟨t₀, ht₀⟩ := he
    have hvn : 0 < ‖v‖ ^ 2 := by positivity
    have hr (t : ℂ) (ht : ‖x + t • v‖ = 1) : ‖t + c‖ = ‖t₀ + c‖ := by
      have h₁ := hnorm t
      have h₂ := hnorm t₀
      rw [ht] at h₁
      rw [ht₀] at h₂
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      apply mul_left_cancel₀ hvn.ne'
      linarith
    by_cases hz : t₀ + c = 0
    · refine ⟨{t₀}, ?_, ?_⟩
      · simp; omega
      · intro t ht _
        have h := hr t ht
        rw [hz, norm_zero] at h
        have ht' : t + c = 0 := norm_eq_zero.mp h
        have : t = t₀ := by linear_combination ht' - hz
        simp [this]
    · obtain ⟨s, hs, hmem⟩ := polynomial_real_affine_circle_zeros p hp (-c) (t₀ + c) hz
      refine ⟨s, hs, ?_⟩
      intro t ht hreal
      let z : ℂ := (t + c) / (t₀ + c)
      have hnz : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_div, hr t ht, div_self (norm_ne_zero_iff.mpr hz)]
      have heq : -c + (t₀ + c) * z = t := by
        dsimp [z]
        field_simp; ring
      have hm := hmem z hnz (by simpa [heq] using hreal)
      simpa [heq] using hm
  · refine ⟨∅, by simp, ?_⟩
    intro t ht
    exact (he ⟨t, ht⟩).elim

end OTConverse
