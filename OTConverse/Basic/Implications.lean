module

public import OTConverse.Basic.Properties
public import KahlerExtension.Extension.WeightBot

/-!
# Elementary implications and the degenerate weight

The estimate on every section implies qualitative extension on lines when the
ambient dimension is at least two. The quantification over weights is unchanged
if one excludes the function identically equal to negative infinity on the domain.
-/

public section

noncomputable section

open Set Filter Topology Metric Module KahlerExtension
open scoped ENNReal NNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G A : Set E} {φ : E → EReal} {cost : ℕ → ℝ → ℝ≥0}

/-- A nonempty bounded domain in positive dimension has positive diameter. -/
theorem IsBoundedDomain.diam_pos [Nontrivial E] (hD : IsBoundedDomain D) :
    0 < diam D := by
  obtain ⟨x, hx⟩ := hD.isConnected.nonempty
  have hy : ∀ᶠ y in 𝓝[≠] x, y ∈ D := mem_nhdsWithin_of_mem_nhds (hD.isOpen.mem_nhds hx)
  obtain ⟨y, hy, hn⟩ := (hy.and eventually_mem_nhdsWithin).exists
  exact Metric.diam_pos ⟨y, hy, x, hx, hn⟩ hD.isBounded

/-- The original domain in a presentation lies in the ambient one. -/
theorem Presentation.subset_ambient (h : Presentation D G A) : D ⊆ G :=
  h.eq_sdiff ▸ sdiff_subset

/-- The omitted set in a presentation is determined by the two domains. -/
theorem Presentation.omitted (h : Presentation D G A) : A = G \ D := by
  rw [h.eq_sdiff, sdiff_sdiff_cancel_left h.subset]

/-- The zero weight is plurisubharmonic on every set. -/
theorem zero_weight (D : Set E) : IsPSHOn (fun _ => 0) D :=
  isPSHOn_const _ (by simp) _

/-- All-weight line extension includes the unweighted case. -/
theorem ExtendsWeightedLines.zero (h : ExtendsWeightedLines D) :
    ExtendsLines D (fun _ => 0) := h _ (zero_weight D)

/-- For the identically negative infinite weight, finite weighted norm forces
the data to vanish on the entire line section. -/
theorem extendsLines_of_weight_bot (hD : IsOpen D) (hw : ∀ z ∈ D, φ z = ⊥) :
    ExtendsLines D φ := by
  intro a L _ f hf hi
  have hz := eqOn_zero_of_weight_bot (hD.preimage (sectionMap_isometry a L).continuous)
    hf.continuousOn (fun z hz => hw (sectionMap a L z) hz) hi
  exact ⟨fun _ => 0, differentiableOn_const _, hz.symm⟩

/-- On a domain, condition (b) is unchanged by excluding the identically
negative infinite weight. -/
theorem extendsWeightedLines_iff_nontrivial (hD : IsOpen D) :
    ExtendsWeightedLines D ↔
      ∀ φ : E → EReal, IsPSHOn φ D → (∃ z ∈ D, φ z ≠ ⊥) → ExtendsLines D φ := by
  refine ⟨fun h φ hp _ => h φ hp, ?_⟩
  intro h φ hp
  by_cases hf : ∃ z ∈ D, φ z ≠ ⊥
  · exact h φ hp hf
  push Not at hf
  exact extendsLines_of_weight_bot hD hf

/-- For condition (c3), the weight identically negative infinite extends by
the same constant, so it too may be omitted. -/
theorem extendsPSH_iff_nontrivial :
    ExtendsPSH D G ↔ ∀ φ : E → EReal, IsPSHOn φ D → (∃ z ∈ D, φ z ≠ ⊥) →
      ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ D := by
  refine ⟨fun h φ hp _ => h φ hp, ?_⟩
  intro h φ hp
  by_cases hf : ∃ z ∈ D, φ z ≠ ⊥
  · exact h φ hp hf
  push Not at hf
  exact ⟨fun _ => ⊥, isPSHOn_const _ bot_lt_top _, fun z hz => (hf z hz).symm⟩

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- The zero extension gives every bound for the degenerate weight, even
on zero-dimensional sections. -/
theorem hasOTAt_of_weight_bot (hD : IsOpen D) (hw : ∀ z ∈ D, φ z = ⊥) :
    HasOTAt cost D φ := by
  intro S _ _ _ _ _ k _ _ a L _
  exact hasExtensionEstimate_of_weight_bot
    (hD.preimage (sectionMap_isometry a L).continuous) hw _

/-- Property OT is unchanged by excluding the identically negative infinite weight. -/
theorem hasOT_iff_nontrivial (hD : IsOpen D) :
    HasOT cost D ↔
      ∀ φ : E → EReal, IsPSHOn φ D → (∃ z ∈ D, φ z ≠ ⊥) → HasOTAt cost D φ := by
  refine ⟨fun h φ hp _ => h φ hp, ?_⟩
  intro h φ hp
  by_cases hf : ∃ z ∈ D, φ z ≠ ⊥
  · exact h φ hp hf
  push Not at hf
  exact hasOTAt_of_weight_bot hD hf

/-- The property for weights bounded above is unchanged by excluding the
identically negative infinite weight. -/
theorem hasBoundedOT_iff_nontrivial (hD : IsOpen D) :
    HasBoundedOT cost D ↔ ∀ φ : E → EReal, IsPSHOn φ D → BoundedAboveOn φ D →
      (∃ z ∈ D, φ z ≠ ⊥) → HasOTAt cost D φ := by
  refine ⟨fun h φ hp hb _ => h φ hp hb, ?_⟩
  intro h φ hp hb
  by_cases hf : ∃ z ∈ D, φ z ≠ ⊥
  · exact h φ hp hb hf
  push Not at hf
  exact hasOTAt_of_weight_bot hD hf

/-- In dimension at least two the restriction to line sections gives a
qualitative extension for the specified weight. -/
theorem HasOTAt.lines (h : HasOTAt cost D φ) (hd : 2 ≤ finrank ℂ E) :
    ExtendsLines D φ := by
  intro a L hne f hf hi
  have hk : 0 < finrank ℂ E - 1 := by omega
  have hdim : finrank ℂ ℂ + (finrank ℂ E - 1) = finrank ℂ E := by
    rw [finrank_self]
    omega
  obtain ⟨F, hF, he, _⟩ := h _ hk hdim a L hne f hf hi
  exact ⟨F, hF, he⟩

/-- The implication (a) to (b) of Theorem 1.3. -/
theorem HasOT.lines (h : HasOT cost D) (hd : 2 ≤ finrank ℂ E) :
    ExtendsWeightedLines D := fun φ hp => HasOTAt.lines (cost := cost) (h φ hp) hd

/-- The implication (a′) to (b′) of Theorem 1.4. -/
theorem HasBoundedOT.lines (h : HasBoundedOT cost D) (hd : 2 ≤ finrank ℂ E) :
    ExtendsLines D (fun _ => 0) :=
  HasOTAt.lines (cost := cost) (h _ (zero_weight D) ⟨0, fun _ _ => by simp⟩) hd

end OTConverse
