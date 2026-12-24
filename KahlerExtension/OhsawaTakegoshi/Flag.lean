module

public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.OhsawaTakegoshi.Rank
public import KahlerExtension.OhsawaTakegoshi.ZeroRank
public import KahlerExtension.OhsawaTakegoshi.Compose

/-!
# From hyperplanes to all codimensions

This file deduces the estimate of Lemma 2.3 in every codimension from
the estimate for hyperplanes, by induction on the codimension. The
hyperplane estimate is a hypothesis, with a constant that is uniform in
the dimension at a fixed upper bound for the diameter. Intermediate
slices can have more than one component.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Module
open scoped ENNReal NNReal

namespace KahlerExtension

universe u

/-- A single constant works in all ambient dimensions for domains of
diameter at most d. The slice may be disconnected, so this version uses
possibly disconnected pseudoconvex open sets as well. -/
def HasHyperplaneExtension (d : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
    finrank ℂ S + 1 = finrank ℂ E →
    ∀ D : Set E, IsPseudoconvex D → Bornology.IsBounded D → diam D ≤ d →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal), IsPSHOn φ D →
      HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ C

/-- The quantitative assertion of Lemma 2.3 for a specified cost.
The cost is fixed before either dimension, the domain, the weight and the data. -/
def IsOhsawaTakegoshiBound (cost : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ k : ℕ, 0 < k → ∀ d : ℝ, 0 ≤ d → 1 ≤ cost k d) ∧
  ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
    ∀ k : ℕ, 0 < k → finrank ℂ S + k = finrank ℂ E →
    ∀ D : Set E, IsPseudoconvex D → IsConnected D → Bornology.IsBounded D →
    ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal), IsPSHOn φ D →
      HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L)
        φ (cost k (diam D))

/-- A hyperplane estimate with constant C at diameter at most d implies the estimate with
constant C^k for affine sections of codimension k, for every k ≥ 0. The bounded pseudoconvex set
D need not be connected. -/
theorem HasHyperplaneExtension.flag {d : ℝ} {C : ℝ≥0} (h : HasHyperplaneExtension.{u} d C)
    (k : ℕ) :
    ∀ {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S],
      finrank ℂ S + k = finrank ℂ E →
      ∀ D : Set E, IsPseudoconvex D → Bornology.IsBounded D → diam D ≤ d →
      ∀ (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal), IsPSHOn φ D →
        HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ
          (C ^ k) := by
  induction k with
  | zero =>
    intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hb hdiam a L φ hφ
    simpa using hasExtensionEstimate_codim_zero a L (by simpa using hdim) D φ
  | succ k ih =>
    intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hb hdiam a L φ hφ
    have hlt : finrank ℂ S < finrank ℂ E := by omega
    obtain ⟨W, hW, i, hfactor⟩ := section_factor_hyperplane a L hlt
    let ι := sectionMap a W.subtypeₗᵢ
    let κ := sectionMap (0 : W) i
    have hpseudo : IsPseudoconvex (ι ⁻¹' D) := hD.section a W.subtypeₗᵢ
    have hbounded := section_bounded_diam hb a W.subtypeₗᵢ
    have hsmall : diam (ι ⁻¹' D) ≤ d := hbounded.2.trans hdiam
    have hφ' : IsPSHOn (φ ∘ ι) (ι ⁻¹' D) := by
      change IsPSHOn (fun z : W => φ (a + (z : E))) {z : W | a + (z : E) ∈ D}
      exact hφ.affine a W.subtypeₗᵢ.toContinuousLinearMap
    have hdim' : finrank ℂ S + k = finrank ℂ W := by omega
    have hinner := ih hdim' (ι ⁻¹' D) hpseudo hbounded.1 hsmall (0 : W) i (φ ∘ ι) hφ'
    have houter := h hW D hD hb hdiam a W.subtypeₗᵢ φ hφ
    have hcomp := houter.comp hinner
    rw [← hfactor] at hcomp
    simpa [pow_succ, mul_comm] using hcomp

/-- Suppose that C d ≥ 1 and that the hyperplane estimate holds with constant C d at diameter at
most d, for every d ≥ 0. Then the estimate of Lemma 2.3 holds in every codimension k ≥ 1 with
constant (C (diam D))^k. -/
theorem IsOhsawaTakegoshiBound.of_hyperplane (C : ℝ → ℝ≥0) (hc : ∀ d, 0 ≤ d → 1 ≤ C d)
    (h : ∀ d, 0 ≤ d → HasHyperplaneExtension.{u} d (C d)) :
    IsOhsawaTakegoshiBound.{u} (fun k d => C d ^ k) := by
  constructor
  · intro k hk d hd
    exact one_le_pow₀ (hc d hd)
  · intro E S _ _ _ _ _ _ _ _ _ _ k hk hdim D hD hconn hb a L φ hφ
    exact HasHyperplaneExtension.flag (h (diam D) diam_nonneg) k hdim D hD hb le_rfl a L φ hφ

end KahlerExtension
