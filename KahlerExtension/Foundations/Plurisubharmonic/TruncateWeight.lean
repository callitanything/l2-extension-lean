module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import KahlerExtension.Foundations.WeightedIntegral

/-!
# Lower truncations of singular plurisubharmonic weights

The reduction following Lemma 2.3 of the manuscript. The supremum
at a point equals one of its arguments, so apply the submean inequality
for that argument. The pole convention is retained throughout.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*}

/-- The lower truncation by the real constant −j. -/
def truncateWeight (ψ : E → EReal) (j : ℕ) (z : E) : EReal :=
  max (ψ z) (↑(-(j : ℝ)) : EReal)

/-- As `j` tends to infinity, the truncations `max (ψ z) (-j)` tend to `ψ z` at every point,
including the poles. -/
theorem truncateWeight_tendsto (ψ : E → EReal) (z : E) :
    Tendsto (fun j : ℕ => truncateWeight ψ j z) atTop (𝓝 (ψ z)) := by
  have hneg : Tendsto (fun j : ℕ => -(j : ℝ)) atTop atBot :=
    tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop
  have he : Tendsto (fun j : ℕ => (↑(-(j : ℝ)) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp hneg
  simpa [truncateWeight] using tendsto_const_nhds.max he

/-- For fixed `w` the density `‖w‖² e^{-t}` is a decreasing function of the extended-real weight
`t`. For `w = 0` it is identically zero, also at `t = -∞`. -/
theorem weightedDensity_antitone (w : ℂ) : Antitone (weightedDensity w) := by
  intro a b hab
  unfold weightedDensity
  exact mul_le_mul_right (EReal.exp_monotone (EReal.neg_le_neg_iff.mpr hab)) _

/-- Replacing the weight `ψ` by its lower truncation does not increase the weighted square
integral of `f` over `D`. -/
theorem weightedIntegral_truncate_le [MeasurableSpace E] (μ : Measure E)
    (D : Set E) (f : E → ℂ) (ψ : E → EReal) (j : ℕ) :
    weightedIntegral μ D f (truncateWeight ψ j) ≤ weightedIntegral μ D f ψ := by
  unfold weightedIntegral
  apply lintegral_mono
  intro z
  exact weightedDensity_antitone _ (le_max_left _ _)

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E} {φ ψ : E → EReal}

/-- The pointwise maximum of two plurisubharmonic functions on `D` is plurisubharmonic on `D`. -/
theorem IsPSHOn.sup (hφ : IsPSHOn φ D) (hψ : IsPSHOn ψ D) :
    IsPSHOn (φ ⊔ ψ) D := by
  refine ⟨hφ.1.sup hψ.1, ?_, ?_⟩
  · intro x hx
    exact max_lt (hφ.2.1 x hx) (hψ.2.1 x hx)
  · intro x v hd M hM
    have hφM : ∀ a : ℂ, ‖a‖ ≤ 1 → φ (x + a • v) ≤ M := by
      intro a ha
      exact (le_max_left _ _).trans (hM a ha)
    have hψM : ∀ a : ℂ, ‖a‖ ≤ 1 → ψ (x + a • v) ≤ M := by
      intro a ha
      exact (le_max_right _ _).trans (hM a ha)
    have hmono (a b : E → EReal) (hab : ∀ z, a z ≤ b z) (z : E) :
        deficit M b z ≤ deficit M a z := by
      apply EReal.toENNReal_le_toENNReal
      exact EReal.sub_le_sub le_rfl (hab z)
    by_cases hx : φ x ≤ ψ x
    · calc
        _ ≤ ∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw := by
          apply lintegral_mono
          intro a
          exact hmono ψ (φ ⊔ ψ) (fun z => le_max_right _ _) _
        _ ≤ deficit M ψ x := hψ.2.2 x v hd M hψM
        _ = deficit M (φ ⊔ ψ) x := by simp only [deficit, Pi.sup_apply, max_eq_right hx]
    · have hx' : ψ x ≤ φ x := le_of_not_ge hx
      calc
        _ ≤ ∫⁻ a : Circle, deficit M φ (x + (a : ℂ) • v) ∂circleLaw := by
          apply lintegral_mono
          intro a
          exact hmono φ (φ ⊔ ψ) (fun z => le_max_left _ _) _
        _ ≤ deficit M φ x := hφ.2.2 x v hd M hφM
        _ = deficit M (φ ⊔ ψ) x := by simp only [deficit, Pi.sup_apply, max_eq_left hx']

/-- The lower truncation `max (ψ z) (-j)` of a plurisubharmonic function on `D` is
plurisubharmonic on `D`. -/
theorem IsPSHOn.truncate (hψ : IsPSHOn ψ D) (j : ℕ) :
    IsPSHOn (truncateWeight ψ j) D := by
  change IsPSHOn (ψ ⊔ fun _ => (↑(-(j : ℝ)) : EReal)) D
  exact hψ.sup (isPSHOn_const (↑(-(j : ℝ)) : EReal) (EReal.coe_lt_top (-(j : ℝ))) D)

end KahlerExtension
