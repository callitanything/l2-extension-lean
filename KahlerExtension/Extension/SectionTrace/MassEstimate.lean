module

public import KahlerExtension.Extension.SectionTrace.QuasiMean
public import KahlerExtension.Extension.SectionTrace.MassSum
public import KahlerExtension.Extension.SectionTrace.MassIntegral
public import KahlerExtension.Extension.SectionTrace.TraceLower

/-!
# A uniform estimate for the translated mass

In Lemma 7.1, the input diagonal coefficients can change with the
smoothing scale. Their integrals, the bound in a fixed inner ball,
and the domain of validity of the exchange are held fixed.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r d : ℝ}
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {m : ℕ} {θ : S → ℝ}
  {B : ℝ}

/-- A bound at x that is uniform over families of coefficients. Let θ ≥ 0 be a C² test with
compact support on the section whose Levi trace is nonnegative outside the ball of radius r. There
is a constant C for all families q(v) of nonnegative C² functions with these properties: the
functions q(L b_j) have the prescribed integrals M_j; q(v) is at most B |v|² at y + L z for |z| <
r and y in the ball about x of radius d; and the Levi form of q(L b_j) in the direction v equals
that of q(v) in the direction L b_j on the translates of the support of θ. The sum over j of the
translated masses of q(L b_j) at x is at most C. -/
theorem exists_mass_estimate (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (b : OrthonormalBasis (Fin m) ℂ S) (hθ : ContDiff ℝ 2 θ)
    (hc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hs : ∀ z : S, r ≤ ‖z‖ → 0 ≤ ∑ j, leviValue θ z (b j)) (x : E) (hd : 0 < d)
    (hB : 0 ≤ B) (M : Fin m → ℝ) :
    ∃ C : ℝ, ∀ q : E → E → ℝ,
      (∀ v, ContDiff ℝ 2 (q v)) → (∀ v z, 0 ≤ q v z) →
      (∀ j, Integrable (q (L (b j))) μ ∧ (∫ y, q (L (b j)) y ∂μ) = M j) →
      (∀ y ∈ ball x d, ∀ v : E, ∀ z : S, ‖z‖ < r → q v (y + L z) ≤ B * ‖v‖ ^ 2) →
      (∀ y ∈ ball x d, ∀ v : E, ∀ j, ∀ z ∈ tsupport θ,
        leviValue (q (L (b j))) (y + L z) v = leviValue (q v) (y + L z) (L (b j))) →
      (∑ j, translatedMass ν L θ (q (L (b j))) x) ≤ C := by
  obtain ⟨C₀, hC₀, htrace⟩ := trace_lower ν b hθ hc hs
  obtain ⟨C, hC⟩ := exists_point_mass_bound μ x hd (mul_nonneg hC₀ hB)
    (∑ j, (∫ z, θ z ∂ν) * M j)
  refine ⟨C, ?_⟩
  intro q hq hq0 hqi hbound hexchange
  let u : Fin m → E → ℝ := fun j => q (L (b j))
  let F : E → ℝ := fun y => ∑ j, translatedMass ν L θ (u j) y
  have hmass := massSum_integral μ ν L hθ hc hθ0 u (fun j => hq _) (fun j z => hq0 _ z)
    (fun j => (hqi j).1)
  have htotal : (∫ z, F z ∂μ) ≤ ∑ j, (∫ z, θ z ∂ν) * M j := by
    rw [hmass.2.2.2]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hqi j).2]
  have hlev : ∀ y ∈ ball x d, ∀ v : E, -(C₀ * B * ‖v‖ ^ 2) ≤ leviValue F y v := by
    intro y hy v
    have he := massSum_levi ν b hθ hc u (fun j => hq _) (hq v) (hexchange y hy v)
    change leviValue F y v = _ at he
    rw [he]
    have hh := htrace (fun z => q v (y + L z))
      ((hq v).continuous.comp (continuous_const.add L.continuous)) (fun z => hq0 v _)
      (B * ‖v‖ ^ 2) (mul_nonneg hB (sq_nonneg ‖v‖)) (hbound y hy v)
    convert hh using 1; ring
  exact hC F hmass.1 hmass.2.1 hmass.2.2.1 htotal hlev

end KahlerExtension
