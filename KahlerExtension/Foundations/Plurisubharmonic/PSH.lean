module

public import KahlerExtension.Foundations.Plurisubharmonic.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Plurisubharmonic functions and restriction to affine sections

We use the disc definition in the mass argument of Lemma 7.1. Subtract
the potential from any finite upper bound on the closed disc to avoid
undefined signed integrals. The constant negative infinity is allowed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ψ : E → EReal} {U V : Set E}

/-- Nonnegative distance from a real upper bound. A pole gives infinity. -/
def deficit (M : ℝ) (ψ : E → EReal) (z : E) : ℝ≥0∞ :=
  ((M : EReal) - ψ z).toENNReal

/-- The disc submean inequality in deficit form. The upper bound need
only hold on the particular closed disc being tested. -/
def IsPSHOn (ψ : E → EReal) (U : Set E) : Prop :=
  UpperSemicontinuousOn ψ U ∧ (∀ x ∈ U, ψ x < ⊤) ∧
  ∀ x v : E, (∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U) →
    ∀ M : ℝ, (∀ a : ℂ, ‖a‖ ≤ 1 → ψ (x + a • v) ≤ M) →
      (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ x

/-- A plurisubharmonic function on `U` is plurisubharmonic on every subset of `U`. -/
theorem IsPSHOn.mono (h : IsPSHOn ψ U) (hs : V ⊆ U) : IsPSHOn ψ V := by
  refine ⟨h.1.mono hs, fun x hx => h.2.1 x (hs hx), ?_⟩
  intro x v hdisc M hM
  exact h.2.2 x v (fun a ha => hs (hdisc a ha)) M hM

/-- A constant function with value less than `+∞` is plurisubharmonic on every set. The value `-∞`
is allowed. -/
theorem isPSHOn_const (c : EReal) (hc : c < ⊤) (U : Set E) :
    IsPSHOn (fun _ => c) U := by
  refine ⟨upperSemicontinuousOn_const, fun _ _ => hc, ?_⟩
  intro x v hdisc M hM
  simp only [deficit, lintegral_const, measure_univ, mul_one, le_refl]

/-- The composition of a plurisubharmonic function on `U` with a complex affine map `z ↦ a + L z`
is plurisubharmonic on the preimage of `U`. -/
theorem IsPSHOn.affine {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
    (h : IsPSHOn ψ U) (a : E) (L : S →L[ℂ] E) :
    IsPSHOn (fun z => ψ (a + L z)) {z | a + L z ∈ U} := by
  let f : S → E := fun z => a + L z
  have hf : Continuous f := continuous_const.add L.continuous
  refine ⟨h.1.comp hf.continuousOn (fun _ hz => hz), (fun z hz => h.2.1 (f z) hz), ?_⟩
  intro x v hdisc M hM
  have hid (z : ℂ) : a + L (x + z • v) = (a + L x) + z • L v := by simp [map_add, map_smul, add_assoc]
  have hd : ∀ z : ℂ, ‖z‖ ≤ 1 → (a + L x) + z • L v ∈ U := by
    intro z hz
    rw [← hid]
    exact hdisc z hz
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ψ ((a + L x) + z • L v) ≤ M := by
    intro z hz
    rw [← hid]
    exact hM z hz
  have ht := h.2.2 (a + L x) (L v) hd M hb
  simpa only [deficit, hid] using ht

end KahlerExtension
