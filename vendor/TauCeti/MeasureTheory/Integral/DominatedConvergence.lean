/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/DominatedConvergence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Dominated convergence away from one point

This file packages the common application of dominated convergence in which a parameterized
family is controlled and converges pointwise away from one exceptional point. When that point has
measure zero, the pointwise hypotheses supply the almost-everywhere hypotheses of the dominated
convergence theorem. It also records the convergence of integrals against cutoffs
which equal one on a closed ball and are supported in shrinking larger balls, and against cutoffs
which equal one on balls exhausting a normed space, the vanishing of the integral of an
integrable function outside growing balls or over growing superlevel sets, as well as
convergence after removing a shrinking neighbourhood of zero from an integrable function
vanishing at zero, and the convergence
of interval integrals `∫ Φ(t, y_i(t)) dt` of a continuous function along maps `y_i` which converge
pointwise, with `Φ` bounded along them or with values in a compact set, or along continuous paths
which converge uniformly, and of `∫ Φ_i(t, y_i(t)) dt` for uniformly converging `Φ_i` along maps
`y_i` which converge uniformly to a constant. An interval integral `∫ t in a..b, f x t` also
depends continuously on `x ∈ s` as soon as `f` is jointly continuous on `s ×ˢ uIcc a b`, including
at boundary points of `s` (such as the endpoints of a closed interval), where Mathlib's
`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` would require continuity
on the whole space. Finally, an almost-everywhere pointwise sum of integrable functions whose
integrated norms are summable is integrable, and the integrals of a series whose partial sums
of norms are dominated, paired with a field of continuous linear maps, sum to the integral of
the paired sum.

## Main declarations

* `TauCeti.tendsto_integral_mul_of_dominated_away`: dominated convergence for a family multiplied
  by a fixed weight, with domination and convergence away from a null point.
* `TauCeti.tendsto_integral_mul_of_bounded_cutoff`: multiplying an integrable function by bounded
  cutoffs tending pointwise to one preserves the integral in the limit.
* `TauCeti.tendsto_integral_smul_of_tendsto_ae`: integrals of an integrable function against
  uniformly bounded scalar multipliers converging almost everywhere converge.
* `TauCeti.tendsto_integral_smul_of_cutoff`: integrals against cutoffs equal to one on
  `closedBall x r` and vanishing off `ball x (r + h)` tend to the integral over `closedBall x r` as
  `h → 0⁺`.
* `TauCeti.tendsto_integral_smul_of_eq_one_ball`: integrals against `[0, 1]`-valued cutoffs equal
  to one on `ball 0 (R i)` with `R i → ∞` tend to the integral over the whole space.
* `TauCeti.tendsto_setIntegral_compl_ball`: the integral of an integrable function outside
  `ball x R` tends to zero as `R → ∞`.
* `TauCeti.tendsto_setIntegral_setOf_le`: the integral of an integrable function over the
  superlevel set `{R ≤ ν}` of a measurable function `ν` tends to zero as `R → ∞`.
* `TauCeti.tendsto_integral_abs_gt`: removing a shrinking neighbourhood of zero recovers the
  integral of an integrable function vanishing at zero.
* `TauCeti.tendsto_intervalIntegral_comp_of_tendsto_of_norm_le`,
  `TauCeti.tendsto_intervalIntegral_comp_of_tendsto`: for continuous `Φ`, the integrals
  `∫_{t₁}^{t₂} Φ(t, y_i(t)) dt` converge when the `y_i` converge pointwise and `Φ` is bounded
  along them, for instance when they stay in a compact set.
* `TauCeti.tendsto_intervalIntegral_comp_of_continuousOn`: the same for bounded `Φ` along
  `u ∘ y_i`, where `u` is continuous on a set containing the values of the `y_i`.
* `TauCeti.tendsto_intervalIntegral_comp_of_tendstoUniformlyOn`: the integrals
  `∫_{t₁}^{t₂} Φ i t (y i t) dt` tend to `∫_{t₁}^{t₂} Φ₀ t x dt` when the `Φ i` converge uniformly
  near `x` to `Φ₀`, continuous along `uIcc t₁ t₂ ×ˢ {x}`, and the `y i` converge uniformly to the
  constant `x`.
* `TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn`: an interval integral of a
  function continuous on `s ×ˢ uIcc a b` is continuous in the parameter on `s`.
* `TauCeti.tendsto_intervalIntegral_norm_sub_of_dominated`:
  `∫ t in a..b, ‖P(t, z) - P(t, z₀)‖ ∂μ → 0` as `z → z₀` within `U` when `z ↦ P(t, z)` is
  continuous on `U` and the norms are dominated on compact subsets of `U`.
* `TauCeti.tendsto_setIntegral_preimage_Ioo_zero`: integrals of an integrable function over the
  shells `{0 < w < η k}` tend to `0` as `η k` tends to `0`.
* `TauCeti.integrable_of_hasSum_of_summable_integral_norm`: an a.e. pointwise sum of integrable
  functions whose integrated norms are summable is integrable.
* `TauCeti.norm_integral_tsum_sub_integral_le`: the integral of an absolutely summable series
  differs from the integral of one term by at most the sum of the integrated norms of the others.
* `MeasureTheory.aestronglyMeasurable_of_ae_hasSum`: an a.e. sum of countably many
  a.e.-strongly measurable functions is a.e.-strongly measurable.
* `TauCeti.hasSum_integral_of_dominated_partialSums`: dominated convergence for countable
  `HasSum` series of Bochner integrals under a uniform integrable bound on finite partial sums.
* `MeasureTheory.hasSum_integral_apply_of_ae_hasSum`: if the partial sums of `‖fᵢ‖` are bounded
  by `G` and `‖φ‖ G` is integrable, the integrals `∫ φ(x) (fᵢ(x)) dμ` sum to `∫ φ(x) (F(x)) dμ`.
* `TendstoUniformlyOn.tendsto_intervalIntegral_comp`: if `F i → f` uniformly on `[[a, b]]`, then
  `∫ g(t, F i t) dt → ∫ g(t, f t) dt` over `a..b` for every jointly continuous `g`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology Set Metric Function

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An a.e. limit along a countably generated filter of functions that are eventually
a.e.-strongly measurable is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_of_tendsto_ae_of_eventually {ι β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → β} {g : α → β} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : AEStronglyMeasurable g μ := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hf)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ↦ f (u (n + N)))
    (fun n ↦ hN _ (Nat.le_add_left N n)) ?_
  filter_upwards [lim] with x hx
  exact hx.comp (hu.comp (tendsto_add_atTop_nat N))

/-- **Dominated convergence away from one point.** Suppose `K i` is eventually a.e.-strongly
measurable, and `K i` is eventually dominated by `K₀` and converges to it away from a point
`x₀` with `μ {x₀} = 0`. If `K₀ * w` is integrable, then the integrals of `K i * w` converge to the
integral of `K₀ * w`. No measurability hypothesis on `w` is needed.

The exceptional point is useful for regularizations of singular kernels. The statement is for an
arbitrary countably generated filter and an arbitrary measure space.
-/
theorem tendsto_integral_mul_of_dominated_away {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {x₀ : α} (hx₀ : μ {x₀} = 0) {K : ι → α → ℝ} {K₀ w : α → ℝ}
    (hK : ∀ᶠ i in l, AEStronglyMeasurable (K i) μ)
    (hint : Integrable (fun x ↦ K₀ x * w x) μ)
    (hle : ∀ᶠ i in l, ∀ x ≠ x₀, |K i x| ≤ |K₀ x|)
    (hlim : ∀ x ≠ x₀, Tendsto (fun i ↦ K i x) l (𝓝 (K₀ x))) :
    Tendsto (fun i ↦ ∫ x, K i x * w x ∂μ) l (𝓝 (∫ x, K₀ x * w x ∂μ)) := by
  have hae : ∀ᵐ x ∂μ, x ≠ x₀ := compl_mem_ae_iff.2 hx₀
  rcases eq_or_neBot l with rfl | hl
  · exact tendsto_bot
  -- The limit `K₀` is a.e.-strongly measurable, being an a.e. limit along a sequence.
  have hK₀ : AEStronglyMeasurable K₀ μ :=
    aestronglyMeasurable_of_tendsto_ae_of_eventually l hK
      (by filter_upwards [hae] with x hx using hlim x hx)
  -- Where `K₀ = 0` the family vanishes, so `K i * w = K i * (K₀ * w / K₀)` a.e.
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ K i x * w x) μ := by
    filter_upwards [hK, hle] with i hi hle'
    refine (hi.mul (hint.aemeasurable.div hK₀.aemeasurable).aestronglyMeasurable).congr ?_
    filter_upwards [hae] with x hx
    by_cases h0 : K₀ x = 0
    · have : K i x = 0 := abs_nonpos_iff.1 (by simpa [h0] using hle' x hx)
      simp [this]
    · simp only [Pi.mul_apply, Pi.div_apply]
      rw [mul_div_cancel_left₀ _ h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖K₀ x * w x‖)
    hmeas ?_ hint.norm ?_
  · filter_upwards [hle] with i hi
    filter_upwards [hae] with x hx
    simp only [norm_mul, Real.norm_eq_abs]
    gcongr ?_ * _
    exact hi x hx
  · filter_upwards [hae] with x hx
    exact (hlim x hx).mul_const _

end TauCeti
