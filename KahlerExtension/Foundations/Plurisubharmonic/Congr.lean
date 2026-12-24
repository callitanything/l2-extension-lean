module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH

/-!
# Localization of the upper bounds and disc tests

The overlap argument in Lemma 5.2(c) uses functions equal on
patches. No behavior outside each test set is required.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {φ ψ : E → EReal}

/-- A function that agrees on `D` with a plurisubharmonic function on `D` is plurisubharmonic on
`D`. -/
theorem IsPSHOn.congr (h : IsPSHOn φ D) (he : EqOn φ ψ D) : IsPSHOn ψ D := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply UpperSemicontinuousWithinAt.congr_of_eventuallyEq (h.1 x hx) hx
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro x hx
    rw [← he hx]
    exact h.2.1 x hx
  · intro x v hdisc M hM
    have hx : x ∈ D := by simpa using hdisc 0 (by simp)
    have hM' : ∀ a : ℂ, ‖a‖ ≤ 1 → φ (x + a • v) ≤ M := by
      intro a ha
      rw [he (hdisc a ha)]
      exact hM a ha
    have hh := h.2.2 x v hdisc M hM'
    have heint : (∫⁻ a : Circle, deficit M φ (x + (a : ℂ) • v) ∂circleLaw) =
        ∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw := by
      apply lintegral_congr
      intro a
      rw [deficit, deficit, he (hdisc a (by simp))]
    rw [heint, deficit, he hx] at hh
    exact hh

/-- If every point of `D` has an open neighborhood on which `ψ` is plurisubharmonic, then `ψ` is
upper semicontinuous on `D` and does not take the value `+∞` there. -/
theorem locally_usc_of_locally_psh
    (hl : ∀ y ∈ D, ∃ U, IsOpen U ∧ y ∈ U ∧ IsPSHOn ψ U) :
    UpperSemicontinuousOn ψ D ∧ (∀ y ∈ D, ψ y < ⊤) := by
  constructor
  · intro y hy
    obtain ⟨U, hU, hyU, hψ⟩ := hl y hy
    have hh := hψ.1 y hyU
    unfold SemicontinuousWithinAt at hh ⊢
    rw [hU.nhdsWithin_eq hyU] at hh
    exact fun c hc => nhdsWithin_le_nhds (hh c hc)
  · intro y hy
    obtain ⟨U, hU, hyU, hψ⟩ := hl y hy
    exact hψ.2.1 y hyU

end KahlerExtension
