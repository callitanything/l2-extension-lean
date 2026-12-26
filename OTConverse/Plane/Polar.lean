module

public import KahlerExtension.Foundations.Pluripolar.PolarCover

/-!
# Polar sets in the plane

We use the local definition in Section 2.1 of the converse theorem. A single
global pole function also gives a witness in this definition.
-/

@[expose] public section

noncomputable section

open Set KahlerExtension

namespace OTConverse

/-- Local polarity. Each pole function must be finite somewhere in its connected
open neighborhood, even when the identically negative infinite function is allowed
as a subharmonic function. -/
def IsPolar (A : Set ℂ) : Prop :=
  ∀ z ∈ A, ∃ (U : Set ℂ) (ψ : ℂ → EReal), IsOpen U ∧ IsConnected U ∧ z ∈ U ∧
    IsPSHOn ψ U ∧ (∃ y ∈ U, ψ y ≠ ⊥) ∧ ∀ w ∈ U ∩ A, ψ w = ⊥

/-- A global subharmonic pole function gives local witnesses for polarity. -/
theorem isPolar_of_isPluripolar {A : Set ℂ} (h : IsPluripolar A) : IsPolar A := by
  obtain ⟨ψ, hp, ⟨y, hy⟩, hA⟩ := h
  exact fun z _ => ⟨univ, ψ, isOpen_univ, isConnected_univ, mem_univ z, hp,
    ⟨y, mem_univ y, hy⟩, fun w hw => hA w hw.2⟩

/-- Every subset of a polar set is polar. -/
theorem IsPolar.mono {A B : Set ℂ} (h : IsPolar A) (hs : B ⊆ A) : IsPolar B := by
  intro z hz
  obtain ⟨U, ψ, hU, hc, hzU, hp, hf, hA⟩ := h z (hs hz)
  exact ⟨U, ψ, hU, hc, hzU, hp, hf, fun w hw => hA w ⟨hw.1, hs hw.2⟩⟩

end OTConverse
