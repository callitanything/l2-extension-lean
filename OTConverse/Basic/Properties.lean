module

public import OTConverse.Plane.Polar
public import KahlerExtension.Ambient.HolExtension
public import KahlerExtension.Foundations.AffineSection.Affine
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Extension properties and polar sections

Definitions 1.1 and 1.2 and the conditions in Theorems 1.3 and 1.4 of
*A Converse to the Ohsawa–Takegoshi Extension Theorem for Bounded Domains*.

We parametrize an affine section by a linear isometry followed by a translation.
The model space may have dimension zero. A holomorphic function is a total
function with a proof of `DifferentiableOn ℂ` on the specified open set.
All agreement conditions concern the entire intersection with the section.

The weights are extended-real-valued. They may be identically minus infinity
on a component. The density at a zero of the datum is then zero. See
`OTConverse.Basic.Conventions` for comparison with nontrivial weights.

The distinction between `ExtendsLines` and `HasOTAt` concerns both the
allowed sections and the bound on the extension. All costs are finite
and independent of the ambient dimension.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Module KahlerExtension
open scoped ENNReal NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A nonempty connected open bounded subset of the ambient space. -/
structure IsBoundedDomain (D : Set E) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- Connectedness includes nonemptiness. -/
  isConnected : IsConnected D
  /-- The domain is bounded. -/
  isBounded : Bornology.IsBounded D

/-- Definition 1.2, in coordinates on each complex line. The first alternative
allows an entire connected component of the section to be removed. -/
def PolarOnLines (G A : Set E) : Prop :=
  ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E) (t : ℂ), t ∈ sectionMap a L ⁻¹' G →
    let V := connectedComponentIn (sectionMap a L ⁻¹' G) t
    V ⊆ sectionMap a L ⁻¹' A ∨ IsPolar (V ∩ sectionMap a L ⁻¹' A)

/-- On every connected open patch of a line inside the ambient set that
meets the original set, the omitted part has a global pole function. -/
def LineDefects (D G : Set E) : Prop :=
  ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E) (V : Set ℂ), IsOpen V → IsConnected V →
    V ⊆ sectionMap a L ⁻¹' G → (V ∩ sectionMap a L ⁻¹' D).Nonempty →
    IsPluripolar (V \ sectionMap a L ⁻¹' D)

/-- Conditions (c1) and (c2) of Theorem 1.3 together with the decomposition
in (c′) of Theorem 1.4. Relative closedness means that the complement in
the open ambient domain is open. -/
structure Presentation (D G A : Set E) : Prop where
  /-- The ambient domain is bounded. -/
  domain : IsBoundedDomain G
  /-- The ambient domain admits a continuous plurisubharmonic exhaustion. -/
  pseudoconvex : IsPseudoconvex G
  /-- The omitted set lies inside the ambient domain. -/
  subset : A ⊆ G
  /-- The omitted set is proper. -/
  proper : A ≠ G
  /-- The omitted set is relatively closed. -/
  open_sdiff : IsOpen (G \ A)
  /-- The omitted set is polar on lines. -/
  polar : PolarOnLines G A
  /-- Removing the omitted set recovers the given domain. -/
  eq_sdiff : D = G \ A

/-- A schlicht envelope, characterized by pseudoconvexity and simultaneous
holomorphic extension. The universal property for Riemann domains is proved
by `IsEnvelope.existsUnique_map` in `OTConverse.Envelope.Universal`. -/
structure IsEnvelope (D G : Set E) : Prop where
  /-- The envelope is pseudoconvex. -/
  pseudoconvex : IsPseudoconvex G
  /-- The envelope is connected. -/
  isConnected : IsConnected G
  /-- The envelope contains the original domain. -/
  subset : D ⊆ G
  /-- All holomorphic functions on the original domain extend. -/
  extendsHolomorphic : ExtendsHolomorphic D G

/-- The admissible constants of Lemma 2.1. Monotonicity is required only for
positive diameter bounds, and the estimate holds simultaneously in all dimensions. -/
def IsOTConstant (cost : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ k : ℕ, 0 < k → MonotoneOn (cost k) (Ioi 0)) ∧
  ∀ {X S : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace S] [BorelSpace S],
    ∀ k : ℕ, 0 < k → finrank ℂ S + k = finrank ℂ X →
    ∀ δ : ℝ, 0 < δ → ∀ G : Set X, IsBoundedDomain G → IsPseudoconvex G → diam G ≤ δ →
    ∀ (a : X) (L : S →ₗᵢ[ℂ] X) (φ : X → EReal), IsPSHOn φ G →
      HasExtensionEstimate (complexVolume X) (complexVolume S) G (sectionMap a L) φ (cost k δ)

/-- A real upper bound on the weight over the entire original set. -/
def BoundedAboveOn (φ : E → EReal) (D : Set E) : Prop :=
  ∃ M : ℝ, ∀ x ∈ D, φ x ≤ (M : EReal)

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- The estimate in Definition 1.1 for a specified weight and all positive
codimensions, including the point case. -/
def HasOTAt (cost : ℕ → ℝ → ℝ≥0) (D : Set E) (φ : E → EReal) : Prop :=
  ∀ {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace S] [BorelSpace S],
    ∀ k : ℕ, 0 < k → finrank ℂ S + k = finrank ℂ E →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E), (sectionMap a L ⁻¹' D).Nonempty →
      HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ
        (cost k (diam D))

/-- Property (OT) of Definition 1.1. One family of constants works for
all plurisubharmonic weights on the domain. -/
def HasOT (cost : ℕ → ℝ → ℝ≥0) (D : Set E) : Prop :=
  ∀ φ : E → EReal, IsPSHOn φ D → HasOTAt cost D φ

/-- Property (OTb) of Definition 1.1. The upper bound can depend on the
weight, but the constants in the estimates cannot. -/
def HasBoundedOT (cost : ℕ → ℝ → ℝ≥0) (D : Set E) : Prop :=
  ∀ φ : E → EReal, IsPSHOn φ D → BoundedAboveOn φ D → HasOTAt cost D φ

/-- Qualitative extension from complex lines for a specified weight. The
extension need only be holomorphic. Its integral is unrestricted. -/
def ExtendsLines (D : Set E) (φ : E → EReal) : Prop :=
  ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), (sectionMap a L ⁻¹' D).Nonempty →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (sectionMap a L ⁻¹' D) →
      weightedIntegral (complexVolume ℂ) (sectionMap a L ⁻¹' D) f (φ ∘ sectionMap a L) < ∞ →
      ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ sectionMap a L) f (sectionMap a L ⁻¹' D)

/-- Condition (b) of Theorem 1.3. Every plurisubharmonic weight passes
the qualitative line test, including the zero weight. -/
def ExtendsWeightedLines (D : Set E) : Prop :=
  ∀ φ : E → EReal, IsPSHOn φ D → ExtendsLines D φ

end OTConverse
