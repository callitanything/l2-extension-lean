module

public import KahlerExtension.Foundations.Plurisubharmonic.Congr
public import KahlerExtension.Foundations.Plurisubharmonic.DeficitLsc
public import KahlerExtension.Foundations.Plurisubharmonic.UniformDisk
public import KahlerExtension.Foundations.Plurisubharmonic.DiscLocal

/-!
# Plurisubharmonicity is local on open sets

Lemma 5.2(c), with the full disc inequality including poles.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {ψ : E → EReal}

/-- If every point of an open set `D` has an open neighborhood on which `ψ` is plurisubharmonic,
then `ψ` is plurisubharmonic on `D`. -/
theorem IsPSHOn.of_local (hD : IsOpen D)
    (hl : ∀ y ∈ D, ∃ U, IsOpen U ∧ y ∈ U ∧ IsPSHOn ψ U) : IsPSHOn ψ D := by
  obtain ⟨husc, htop⟩ := locally_usc_of_locally_psh hl
  refine ⟨husc, htop, ?_⟩
  intro x v hd M hM
  let w : ℂ → ℝ≥0∞ := fun z => localDeficit D M ψ (x + z • v)
  have hw : LowerSemicontinuous w :=
    (lowerSemicontinuous_localDeficit hD husc M).comp (by fun_prop)
  have hdisc : ∀ z : ℂ, ‖z‖ < 1 → ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0),
      (∫⁻ a : Circle, w (p.1 + (a : ℂ) * p.2) ∂circleLaw) ≤ w p.1 := by
    intro z hz
    exact locally_supermean_on_disc hl hd hM z hz
  have hh := disc_supermean hw hdisc
  have hx : x ∈ D := by simpa using hd 0 (by simp)
  have heq : (fun a : Circle => w (a : ℂ)) =
      (fun a : Circle => deficit M ψ (x + (a : ℂ) • v)) := by
    funext a
    simp [w, localDeficit, hd (a : ℂ) (by simp)]
  rw [heq] at hh
  simpa [w, localDeficit, hx] using hh

end KahlerExtension
