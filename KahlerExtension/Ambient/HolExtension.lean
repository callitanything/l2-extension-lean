module

public import KahlerExtension.Ambient.ExtendsPSH
public import KahlerExtension.Foundations.Plurisubharmonic.DiscSquare
public import KahlerExtension.Cutoffs.LocalContinuation

/-!
# Unweighted holomorphic extension from local removability

For Lemma 5.3 take the weight to be the squared norm of the data.
This choice is plurisubharmonic and gives a density bounded by one.
Uniqueness is equality on the larger domain.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace KahlerExtension

/-- The density |z|² e^{-|z|²} is at most one for every complex number z. -/
theorem weightedDensity_norm_sq_le_one (z : ℂ) :
    weightedDensity z ((‖z‖ ^ 2 : ℝ) : EReal) ≤ 1 := by
  rw [weightedDensity_coe]
  have h : ‖z‖ ^ 2 * Real.exp (-(‖z‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hh := Real.add_one_le_exp (‖z‖ ^ 2)
    linarith
  simpa using ENNReal.ofReal_le_ofReal h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G : Set E}

/-- Every holomorphic function f on `D` extends to `G`: there is a holomorphic function on `G` that
equals f at every point of `D`. The inclusion `D ⊆ G` is not part of the definition. -/
def ExtendsHolomorphic (D G : Set E) : Prop :=
  ∀ f : E → ℂ, DifferentiableOn ℂ f D → ∃ F : E → ℂ, DifferentiableOn ℂ F G ∧ EqOn F f D

/-- Suppose that every holomorphic function on `D` extends to `G` and that `D ⊆ G ⊆ closure D`.
Then the extension of each `f` exists, and any two extensions agree at every point of `G`.
Functions are total, so no assertion is made outside `G`. -/
theorem unique_extension_of_dense (h : ExtendsHolomorphic D G) (hDG : D ⊆ G)
    (hGD : G ⊆ closure D) (f : E → ℂ) (hf : DifferentiableOn ℂ f D) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F G ∧ EqOn F f D ∧
      ∀ g : E → ℂ, DifferentiableOn ℂ g G → EqOn g f D → EqOn g F G := by
  obtain ⟨F, hF, hFf⟩ := h f hf
  refine ⟨F, hF, hFf, ?_⟩
  intro g hg hgf
  exact (hgf.trans hFf.symm).of_subset_closure hg.continuousOn hF.continuousOn hDG hGD

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsOpenPosMeasure]

/-- Lemma 5.3 in abstract form. Let `D ⊆ G` be open sets with `μ D < ∞`. If square-integrable
holomorphic functions extend locally across `G \ D` near `closure D`, and every plurisubharmonic
function on `D` extends to `G`, then every holomorphic function on `D` extends to `G`. No
integrability of the function is assumed. -/
theorem HasLocalL2Removal.extends_holomorphic (h : HasLocalL2Removal μ D G)
    (hD : IsOpen D) (hG : IsOpen G) (hDG : D ⊆ G) (hμ : μ D < ∞)
    (hext : ExtendsPSH D G) : ExtendsHolomorphic D G := by
  intro f hf
  let φ : E → EReal := fun z => ((‖f z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨ψ, hψ, heq⟩ := hext φ (isPSHOn_norm_sq hf)
  have hfin : weightedIntegral μ D f φ < ∞ := by
    apply lt_of_le_of_lt _ hμ
    calc
      weightedIntegral μ D f φ ≤ ∫⁻ _ in D, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro z
        exact weightedDensity_norm_sq_le_one (f z)
      _ = μ D := setLIntegral_one D
  obtain ⟨F, hF, hFf, _⟩ := h.continuation hD hG hDG hψ.1 hψ.2.1 heq f hf hfin
  exact ⟨F, hF, hFf⟩

end KahlerExtension
