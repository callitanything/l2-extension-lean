module

public import KahlerExtension.Foundations.Plurisubharmonic.Regular

/-! # Localization of small values on a compact set -/

public section

open Set

namespace OTConverse

/-- On a compact set, the sufficiently small values of a continuous nonnegative function
lie in any open neighbourhood of its zero set. -/
theorem compact_small_values {α : Type*} [TopologicalSpace α] {K U : Set α}
    {f : α → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hn : ∀ x ∈ K, 0 ≤ f x) (hz : ∀ x ∈ K, f x = 0 → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, f x ≤ δ → x ∈ U := by
  classical
  let S := K \ U
  have hS : IsCompact S := hK.diff hU
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hs hf.continuousOn
    have hxpos : 0 < f x := lt_of_le_of_ne (hn x hx.1) (fun he => hx.2 (hz x hx.1 he.symm))
    refine ⟨f x / 2, half_pos hxpos, ?_⟩
    intro y hy hyf
    by_contra hyu
    have hxy : f x ≤ f y := hmin ⟨hy, hyu⟩
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx _
    by_contra hxu
    exact hs ⟨x, hx, hxu⟩

/-- Two continuous equations on a compact set are uniformly localized near their common
zero set. -/
theorem compact_two_equations {α : Type*} [TopologicalSpace α] {K U : Set α}
    {f g : α → ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ x ∈ K, f x = 0 → g x = 0 → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, |f x| ≤ δ → |g x| ≤ δ → x ∈ U := by
  obtain ⟨η, hη, h⟩ := compact_small_values hK hU (hf.abs.add hg.abs)
    (fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by
      intro x hx hzfg
      change |f x| + |g x| = 0 at hzfg
      have hf0 : |f x| = 0 := by have := abs_nonneg (g x); linarith [abs_nonneg (f x)]
      have hg0 : |g x| = 0 := by have := abs_nonneg (f x); linarith [abs_nonneg (g x)]
      exact hz x hx (abs_eq_zero.mp hf0) (abs_eq_zero.mp hg0))
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro x hx hfx hgx
  apply h x hx
  change |f x| + |g x| ≤ η
  linarith

end OTConverse
