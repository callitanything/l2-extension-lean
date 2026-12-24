module

public import KahlerExtension.Contact.PlaneEstimates.PolarCutoffs
public import KahlerExtension.Foundations.AffineSection.SupportPull
public import KahlerExtension.Contact.Configuration.ContactBall

/-!
# The normalized pole condition at a contact point

Lemma 6.1 uses this consequence of the localization step and
regularization. It is enough to use smooth functions on the plane,
with the sign and Levi bounds restricted to a compact subset.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Let P be any complex two-plane on which the Levi form of `q` is at least c ‖v‖² at every point
of the closed ball of radius `r` about `p`, for some c > 0. Then for almost every y in the
orthogonal complement of P, the pole condition `HasPlanePoles` holds on the translate y + P for the
slice of `D`, every compact subset S of the slice of the open ball, and the part of S where `q` ≥ t,
for every t > 0. The exceptional set of translates does not depend on S or t. -/
def HasContactPoles (D : Set E) (p : E) (r : ℝ) (q : E → ℝ) : Prop :=
  ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
    (∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall p r, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ leviValue q z v) →
    ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      let L := sectionMap y.val P.subtypeₗᵢ
      ∀ S : Set P, IsCompact S → S ⊆ L ⁻¹' ball p r → ∀ t : ℝ, 0 < t →
        HasPlanePoles (L ⁻¹' D) S (S ∩ {z | t ≤ q (L z)})

end KahlerExtension
