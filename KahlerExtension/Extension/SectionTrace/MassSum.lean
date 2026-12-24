module

public import KahlerExtension.Extension.SectionTrace.MassExchange
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Summing the exchanged directions

Moving the derivatives to a test of nonnegative trace outside a
small ball in Lemma 7.1 requires a simultaneous sum in all directions.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v x : E} {g : E → ℝ}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {L : S →ₗᵢ[ℂ] E} {m : ℕ}
  {θ : S → ℝ}

/-- Suppose that for every j, on x + L(supp θ), the Levi form of u_j in the direction v equals
that of g in the direction L b_j. Then the Levi form at x of the sum of the translated masses of
the u_j in the direction v is the sum over j of the integrals of g on the section through x
against the Levi form of θ in the direction b_j. -/
theorem massSum_levi (ν : Measure S) [ν.IsAddHaarMeasure]
    (b : OrthonormalBasis (Fin m) ℂ S) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (u : Fin m → E → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hg : ContDiff ℝ 2 g)
    (hx : ∀ j, ∀ z ∈ tsupport θ,
      leviValue (u j) (x + L z) v = leviValue g (x + L z) (L (b j))) :
    leviValue (fun y => ∑ j, translatedMass ν L θ (u j) y) x v =
      ∑ j, ∫ z, g (x + L z) * leviValue θ z (b j) ∂ν := by
  have hrec (s : Finset (Fin m)) :
      ContDiff ℝ 2 (fun y => ∑ j ∈ s, translatedMass ν L θ (u j) y) ∧
      leviValue (fun y => ∑ j ∈ s, translatedMass ν L θ (u j) y) x v =
        ∑ j ∈ s, leviValue (translatedMass ν L θ (u j)) x v := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const, leviValue_const 0 x v⟩
    | @insert j s hj ih =>
      have hdiff := translatedMass_contDiff_two (ν := ν) L hθ hc (hu j)
      have heq : (fun y => ∑ i ∈ insert j s, translatedMass ν L θ (u i) y) =
          (fun y => translatedMass ν L θ (u j) y + ∑ i ∈ s, translatedMass ν L θ (u i) y) := by
        funext y
        exact Finset.sum_insert hj
      rw [heq]
      refine ⟨hdiff.add ih.1, ?_⟩
      rw [leviValue_add hdiff.contDiffAt ih.1.contDiffAt v, ih.2, Finset.sum_insert hj]
  rw [(hrec Finset.univ).2]
  apply Finset.sum_congr rfl
  intro j hj
  exact translatedMass_exchange (ν := ν) (b j) hθ hc (hu j) hg (hx j)

end KahlerExtension
