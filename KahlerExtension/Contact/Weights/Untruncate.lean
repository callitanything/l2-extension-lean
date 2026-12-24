module

public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH
public import KahlerExtension.Foundations.Plurisubharmonic.RealTruncate
public import KahlerExtension.Foundations.Plurisubharmonic.Decreasing
public import KahlerExtension.Foundations.Plurisubharmonic.Comparison
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight

/-!
# Lower truncations on one common neighborhood

In Lemma 6.3, the extension property for nonnegative real weights
suffices on a common open set. The complement there must be null.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U W D : Set E}

/-- Let `U` and `W` be open sets with `D ⊆ U` such that `W \ D` is a null set. If every measurable
nonnegative real function that is plurisubharmonic on `U` has a plurisubharmonic extension from
`W ∩ D` to `W`, then the same holds for every plurisubharmonic function on `U`, with the value -∞
allowed. -/
theorem extend_of_nonnegative (hU : IsOpen U) (hD : D ⊆ U)
    (hW : IsOpen W) (hn : μ (W \ D) = 0)
    (he : ∀ u : E → ℝ, Measurable u → (∀ z, 0 ≤ u z) →
      IsPSHOn (fun z => (u z : EReal)) U →
      ∃ ψ : E → EReal, IsPSHOn ψ W ∧ EqOn ψ (fun z => (u z : EReal)) (W ∩ D))
    (φ : E → EReal) (hφ : IsPSHOn φ U) :
    ∃ ψ : E → EReal, IsPSHOn ψ W ∧ EqOn ψ φ (W ∩ D) := by
  let q : ℕ → E → ℝ := fun n z => realTruncation U φ (-(n : ℝ)) z + (n : ℝ)
  have hqm (n : ℕ) : Measurable (q n) :=
    (hφ.realTruncation_measurable hU _).add measurable_const
  have hq0 (n : ℕ) (z : E) : 0 ≤ q n z := by
    by_cases hz : z ∈ U
    · have heq := hφ.realTruncation_eq (-(n : ℝ)) hz
      have hl : ((-(n : ℝ)) : EReal) ≤ (realTruncation U φ (-(n : ℝ)) z : EReal) := by
        rw [heq]
        exact le_max_right _ _
      have hl' : -(n : ℝ) ≤ realTruncation U φ (-(n : ℝ)) z := by exact_mod_cast hl
      dsimp [q]
      linarith
    · simp [q, realTruncation, hz]
  have hqpsh (n : ℕ) : IsPSHOn (fun z => (q n z : EReal)) U := by
    have hh := (hφ.realTruncation_psh (-(n : ℝ))).add
      (isPSHOn_const ((n : ℝ) : EReal) (EReal.coe_lt_top _) U)
    simpa only [q, EReal.coe_add] using hh
  choose p hp using fun n => he (q n) (hqm n) (hq0 n) (hqpsh n)
  let F : ℕ → E → EReal := fun n z => p n z + ((-(n : ℝ) : ℝ) : EReal)
  have hFpsh (n : ℕ) : IsPSHOn (F n) W := by
    exact (hp n).1.add (isPSHOn_const ((-(n : ℝ) : ℝ) : EReal) (EReal.coe_lt_top _) W)
  have hFeq (n : ℕ) (z : E) (hz : z ∈ W ∩ D) : F n z = truncateWeight φ n z := by
    have hqeq := hφ.realTruncation_eq (-(n : ℝ)) (hD hz.2)
    have hpeq := (hp n).2 hz
    dsimp [F, q] at hpeq ⊢
    rw [hpeq, hqeq]
    change max (φ z) ((-(n : ℝ)) : EReal) + ((n : ℝ) : EReal) - ((n : ℝ) : EReal) =
      max (φ z) ((-(n : ℝ)) : EReal)
    exact EReal.add_sub_cancel_right
  have haeD : ∀ᵐ z ∂μ.restrict W, z ∈ D := by
    apply (ae_restrict_iff' hW.measurableSet).2
    have hbad : ∀ᵐ z ∂μ, z ∉ W \ D :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn)
    filter_upwards [hbad] with z hz hzW
    by_contra hzD
    exact hz ⟨hzW, hzD⟩
  have hmono : ∀ z ∈ W, Antitone (fun n => F n z) := by
    intro z hz
    apply antitone_nat_of_succ_le
    intro n
    apply (hFpsh (n + 1)).le_of_ae_le (μ := μ) hW (hFpsh n).1 _ z hz
    filter_upwards [haeD, ae_restrict_mem hW.measurableSet] with y hyD hyW
    rw [hFeq (n + 1) y ⟨hyW, hyD⟩, hFeq n y ⟨hyW, hyD⟩]
    unfold truncateWeight
    apply max_le_max le_rfl
    exact_mod_cast (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
  refine ⟨fun z => ⨅ n, F n z, isPSHOn_iInf hFpsh hmono, ?_⟩
  intro z hz
  have hlim : Tendsto (fun n => F n z) atTop (𝓝 (φ z)) := by
    convert truncateWeight_tendsto φ z using 1
    funext n
    exact hFeq n z hz
  exact tendsto_nhds_unique (tendsto_atTop_iInf (hmono z hz.1)) hlim

end KahlerExtension
