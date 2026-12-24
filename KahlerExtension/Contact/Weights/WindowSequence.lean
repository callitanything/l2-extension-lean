module

public import KahlerExtension.Contact.Weights.LocalEnergy
public import KahlerExtension.Foundations.Averages.LocalAverage

/-!
# Simultaneous approximation on two cutoff supports

Keep the upper bounds fixed when the additional compact test
set changes in Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F S : Set E} {K : ℝ} {U : Set E} {u : E → ℝ} {M : ℝ}
  {ξ : E → ℝ} {Y : Set E} {γ : E → ℝ} {H R : ℝ}

/-- Let u ≥ 0 be plurisubharmonic on the open set `U`, with weight windows (ξ, M) for `F` and (γ,
R) for `S`, and let `Y ⊆ U` be compact. There are smooth functions f_n that on the supports of ξ
and γ and on `Y` have values in one interval [0, B] and nonnegative Levi form, and that converge
to u at every point of `S`. For all large n they are at most M on the support of ξ and at most R
on the support of γ. -/
theorem weight_window_sequence (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z)
    (hξ : IsWeightWindow U u F ξ M H)
    (hγ : IsWeightWindow U u S γ R K) (hY : IsCompact Y) (hy : Y ⊆ U) :
    ∃ f : ℕ → E → ℝ, ∃ B : ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧
      (∀ z ∈ tsupport ξ ∪ tsupport γ ∪ Y, f n z ∈ Icc (0 : ℝ) B ∧ ∀ v, 0 ≤ leviValue (f n) z v)) ∧
      (∀ᶠ n in atTop, (∀ z ∈ tsupport ξ, f n z ≤ M) ∧ (∀ z ∈ tsupport γ, f n z ≤ R)) ∧
      ∀ z ∈ S, Tendsto (fun n => f n z) atTop (𝓝 (u z)) := by
  let Q := tsupport ξ ∪ tsupport γ ∪ Y
  have hQc : IsCompact Q := (hξ.2.1.union hγ.2.1).union hY
  have hQU : Q ⊆ U := by
    dsimp [Q]
    exact union_subset (union_subset hξ.2.2.1 hγ.2.2.1) hy
  obtain ⟨f, B, hf, hevent, hlim⟩ := local_averages hU hu h0 hQc hQU
  obtain ⟨V₁, hV₁, hξV, hM⟩ := hξ.2.2.2.2.2.2.1
  obtain ⟨V₂, hV₂, hγV, hR⟩ := hγ.2.2.2.2.2.2.1
  have he₁ := hevent (tsupport ξ) V₁ M hξ.2.1 hξV hV₁ hM
  have he₂ := hevent (tsupport γ) V₂ R hγ.2.1 hγV hV₂ hR
  refine ⟨f, B, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hf n).1, ?_⟩
    intro z hz
    have hh := (hf n).2 z hz
    exact ⟨⟨(h0 z (hQU hz)).trans hh.1, hh.2.1⟩, hh.2.2⟩
  · filter_upwards [he₁, he₂] with n hn₁ hn₂
    constructor
    · intro z hz
      exact hn₁ z ⟨Or.inl (Or.inl hz), hz⟩
    · intro z hz
      exact hn₂ z ⟨Or.inl (Or.inr hz), hz⟩
  · intro z hz
    apply hlim z
    exact Or.inl (Or.inr (hγ.subset hz))

end KahlerExtension
