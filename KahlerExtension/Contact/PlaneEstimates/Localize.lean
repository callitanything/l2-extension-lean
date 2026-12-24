module

public import KahlerExtension.Foundations.Pluripolar.CountablePolar
public import KahlerExtension.Contact.PlaneEstimates.CorrectBoundary
public import KahlerExtension.Localization.MetricLocalization

/-!
# Application of the localization principle on a single ball

A pluripolar exception on the boundary can be handled by countably
many strict tests. Proposition 4.1 is left as an explicit hypothesis
in precisely the form used for Lemma 6.1.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D U : Set E} {q : E → ℝ} {p : E} {r c : ℝ}

/-- The localization property with a pluripolar exception on the sphere. Let q be smooth near a
closed ball in `U`, with Levi form at least c |·|² for some c > 0. If the part of the sphere
outside `D` where q ≥ 0 is pluripolar, then the part of the open ball outside `D` where q > 0 is
pluripolar. -/
theorem HasBallLocalization.polar_boundary (h : HasBallLocalization D U)
    (hD : IsOpen D) (hU : closedBall p r ⊆ U) (hr : 0 < r)
    (hq : ∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hc : 0 < c) (hl : ∀ z ∈ closedBall p r, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue q z v)
    (hp : IsPluripolar {z | z ∈ sphere p r ∧ z ∉ D ∧ 0 ≤ q z}) :
    IsPluripolar {z | z ∈ ball p r ∧ z ∉ D ∧ 0 < q z} := by
  obtain ⟨ψ, hψ, hfinite, hpole⟩ := hp
  obtain ⟨u, hu, hcover⟩ := exists_boundary_corrections hD hq hl hψ hpole
  let A : ℕ → Set E := fun j => {z | z ∈ ball p r ∧ z ∉ D ∧ 0 < u j z}
  have hA (j : ℕ) : IsPluripolar (A j) :=
    h p r hr hU (u j) (hu j).1 ⟨c, hc, (hu j).2.1⟩ (hu j).2.2
  have hpole' : IsPluripolar {z | ψ z = ⊥} := ⟨ψ, hψ, hfinite, fun z hz => hz⟩
  apply (hpole'.union (isPluripolar_iUnion hA)).mono
  intro z hz
  by_cases hzψ : ψ z = ⊥
  · exact Or.inl hzψ
  · obtain ⟨j, hj⟩ := hcover z hz.1 hz.2.2 hzψ
    exact Or.inr (mem_iUnion.mpr ⟨j, ⟨hz.1, hz.2.1, hj⟩⟩)

end KahlerExtension
