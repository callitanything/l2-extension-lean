module

public import OTConverse.Basic.Constant
public import OTConverse.Envelope.Universal
public import OTConverse.Lines.Dense
public import OTConverse.Sections.Removal

/-!
# Transfer of extension estimates

The local removal theorem is applied in the intrinsic coordinates of
each affine subspace, including the one-point space. The two domains
have the same diameter. All constants in the transferred estimates are
therefore unchanged.
-/

public section

noncomputable section

open Set Metric MeasureTheory Module KahlerExtension
open scoped ENNReal NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G A : Set E} {φ ψ : E → EReal} {cost : ℕ → ℝ → ℝ≥0}

/-- The omitted set in every presentation is null, as asserted in
Theorem 1.4. -/
theorem Presentation.null (h : Presentation D G A) (hD : IsBoundedDomain D) :
    complexVolume E A = 0 := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hrem := h.lines.localRemoval hD.isOpen h.domain.isOpen
  have hn := open_and_null_of_locally_null (μ := complexVolume E) (X := D) h.domain.isOpen
    (fun x hx => by
      obtain ⟨U, hU, hxu, _, hn, _⟩ := hrem x hx univ Filter.univ_mem
      exact ⟨U, hU, hxu, hn⟩)
  rw [h.omitted, ← inter_eq_self_of_subset_left (h.dense hD.isConnected.nonempty)]
  exact hn.2

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuation in an arbitrary affine section preserves the weighted
integral when the weight extends. On components that miss the original
domain, the continuation may be taken to be zero. -/
theorem Presentation.continuation (h : Presentation D G A) (hD : IsOpen D)
    (hp : IsPSHOn ψ G) (he : EqOn ψ φ D)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    HasNormPreservingContinuation (complexVolume S) (sectionMap a L ⁻¹' D)
      (sectionMap a L ⁻¹' G) (φ ∘ sectionMap a L) (ψ ∘ sectionMap a L) := by
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  have hi := (sectionMap_isometry a L).continuous
  have hx := hD.preimage hi
  have hy := h.domain.isOpen.preimage hi
  have hr := (h.lines.section a L).localRemoval hx hy
  have hp' : IsPSHOn (ψ ∘ sectionMap a L) (sectionMap a L ⁻¹' G) :=
    hp.affine a L.toContinuousLinearMap
  exact hr.continuation hx hy (preimage_mono h.subset_ambient) hp'.1 hp'.2.1
    (fun _ hz => he hz)

/-- Lemma 3.8. The estimate for an extended weight on the pseudoconvex
domain transfers to the original domain with the same constant. -/
theorem Presentation.transfer (h : Presentation D G A) (hD : IsBoundedDomain D)
    (hc : IsOTConstant cost) (hp : IsPSHOn ψ G) (he : EqOn ψ φ D) :
    HasOTAt cost D φ := by
  intro S _ _ _ _ _ k hk hdim a L hne
  have hdiam := (bounded_diam_of_sandwich hD.isBounded h.subset_ambient
    (h.dense hD.isConnected.nonempty)).2
  have hn := hne.mono (preimage_mono h.subset_ambient)
  have hh := hc.hasOT h.domain h.pseudoconvex ψ hp k hk hdim a L hn
  rw [hdiam] at hh
  exact hh.transfer hD.isOpen.measurableSet h.subset_ambient he (h.continuation hD.isOpen hp he a L)

/-- In a presentation satisfying (c3), extending the weight |f|² gives
holomorphic extension for every holomorphic f. Thus this particular
ambient domain is the envelope. -/
theorem Presentation.envelope (h : Presentation D G A) (hD : IsBoundedDomain D)
    (hp : ExtendsPSH D G) : IsEnvelope D G := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hr := h.lines.localRemoval hD.isOpen h.domain.isOpen
  exact ⟨h.pseudoconvex, h.domain.isConnected, h.subset_ambient,
    hr.extends_holomorphic hD.isOpen h.domain.isOpen h.subset_ambient
      hD.isBounded.measure_lt_top hp⟩

/-- The full estimate for a presentation satisfying (c3). -/
theorem Presentation.hasOT (h : Presentation D G A) (hD : IsBoundedDomain D)
    (hc : IsOTConstant cost) (hp : ExtendsPSH D G) : HasOT cost D := by
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := hp φ hφ
  exact h.transfer hD hc hψ he

end OTConverse
