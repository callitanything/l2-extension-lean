module

public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.Levi.Levi
public import KahlerExtension.Cutoffs.Smooth.SectionCutoffs

/-!
# Localizing the restricted metric

Pull the metric and its smooth cutoffs back to the plane before
invoking the localization input in Lemma 6.1. No distance on a
possibly disconnected section needs to be chosen.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D U : Set E}

/-- The strict smooth test case of Proposition 4.1. Only the part of
the missing set inside the ball and its boundary is tested. -/
def HasBallLocalization (D U : Set E) : Prop :=
  ∀ p : E, ∀ r : ℝ, 0 < r → closedBall p r ⊆ U →
    ∀ q : E → ℝ, (∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y) →
      (∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall p r, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue q z v) →
      (∀ z ∈ sphere p r, z ∉ D → q z < 0) →
      IsPluripolar {z | z ∈ ball p r ∧ z ∉ D ∧ 0 < q z}

/-- Restricted form of the localization input for Proposition 4.1.
The cutoffs stand in for completeness in the proof, and the Levi
bound of the test is strict on the closed ball. -/
def HasCutoffLocalization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Prop :=
  ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
    ∀ (D U : Set P) (T : P → P →L[ℂ] P), IsOpen D → IsOpen U → D ⊆ U →
      ContDiffOn ℝ ∞ T D → (∀ z ∈ D, ∀ v, v ≠ 0 → 0 < formValue (T z) v) →
      IsClassicallyClosed D T → HasSmoothCutoffs D T → HasBallLocalization D U

/-- Assume the localization property on all complex two-planes. Let D ⊆ U be open sets of E and
let D carry a smooth, positive definite, closed form with cutoffs as in Lemma 3.1(a). Then for
every complex two-plane P and every translate y + P the localization statement holds for the
sections of D and U. -/
theorem HasCutoffLocalization.sections (h : HasCutoffLocalization E)
    {A : E → E →L[ℂ] E} (hD : IsOpen D) (hU : IsOpen U) (hi : D ⊆ U)
    (hs : ContDiffOn ℝ ∞ A D) (hp : ∀ z ∈ D, ∀ v, v ≠ 0 → 0 < formValue (A z) v)
    (hclosed : IsClassicallyClosed D A) (hc : HasSmoothCutoffs D A) :
    ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
      ∀ y : (Pᗮ : Submodule ℂ E),
        let L := sectionMap y.val P.subtypeₗᵢ
        HasBallLocalization (L ⁻¹' D) (L ⁻¹' U) := by
  intro P hP y L
  have hL : Continuous L := (sectionMap_isometry _ _).continuous
  apply h P hP _ _ (sectionForm y.val P.subtypeₗᵢ A) (hD.preimage hL)
    (hU.preimage hL) (preimage_mono hi) (sectionForm_contDiffOn hs _ _) _
    (hclosed.section hD (hs.of_le (by simp)) _ _) (hc.section _ _)
  intro z hz v hv
  rw [sectionForm_apply]
  exact hp (L z) hz _ (fun he => hv (P.subtypeₗᵢ.injective (he.trans (map_zero _).symm)))

end KahlerExtension
