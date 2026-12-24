module

public import KahlerExtension.Foundations.Pluripolar.Normalize
public import KahlerExtension.Foundations.Pluripolar.PoleRegular
public import KahlerExtension.Contact.PlaneEstimates.PoleLimit

/-!
# Compact subsets of a pluripolar defect

A pole for a compact set gives a smooth barrier of controlled
size on a larger compact set. The pointwise lower bound also
yields a normalized sequence for the two tests in Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S K : Set E} {ψ : E → EReal}

/-- Let ψ be plurisubharmonic on the whole space, and let `K ⊆ S` be compact sets with ψ = -∞ on
`K`. There is a number M such that for every b > 0 some smooth w satisfies w ≤ 0 and has
nonnegative Levi form on `S`, is at least (ψ - M) / b at the points of `S` where ψ is finite, and
is less than -1 on `K`. The number M does not depend on b. -/
theorem IsPSHOn.smooth_pole (h : IsPSHOn ψ univ) (hS : IsCompact S)
    (hK : IsCompact K) (hk : K ⊆ S) (hp : ∀ z ∈ K, ψ z = ⊥) :
    ∃ M : ℝ, ∀ b : ℝ, 0 < b →
      ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      (∀ z ∈ S, w z ≤ 0 ∧ (ψ z ≠ ⊥ → ((ψ z).toReal - M) / b ≤ w z) ∧
        ∀ v, 0 ≤ leviValue w z v) ∧
      (∀ z ∈ K, w z < -1) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨R, hSR⟩ := hS.isBounded.subset_ball (0 : E)
  obtain ⟨M, _, hM⟩ := h.compact_bound (isCompact_closedBall (0 : E) R) (subset_univ _)
  have hball : ∀ z ∈ ball (0 : E) R, ψ z ≤ (M : EReal) :=
    fun z hz => hM z (ball_subset_closedBall hz)
  refine ⟨M, ?_⟩
  intro b hb
  obtain ⟨f, hf, hfS, hfK⟩ := (h.mono (subset_univ (ball (0 : E) R))).regular_pole
    isOpen_ball hball hS hSR hK hk hp hb
  exact normalize_regularization hb hf hfS hfK

/-- If `K \ D` is a compact pluripolar subset of the compact set `S`, then the normalized poles
`HasPlanePoles D S K` exist. -/
theorem IsPluripolar.planePoles {D : Set E} (hp : IsPluripolar (K \ D))
    (hS : IsCompact S) (hK : IsCompact (K \ D)) (hk : K \ D ⊆ S) :
    HasPlanePoles D S K := by
  obtain ⟨ψ, hψ, hfinite, hzero⟩ := hp
  obtain ⟨M, hM⟩ := hψ.smooth_pole hS hK hk hzero
  apply hasPlanePoles_of_normalized hS hψ hfinite
  intro j
  exact hM ((j : ℝ) + 1) (by positivity)

end KahlerExtension
