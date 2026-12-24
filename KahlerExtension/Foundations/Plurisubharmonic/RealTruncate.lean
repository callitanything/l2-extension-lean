module

public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight
public import KahlerExtension.Foundations.Plurisubharmonic.Congr

/-!
# Real truncations on open sets

Truncate from below before taking a real convolution in Lemma 6.1.
The values outside the specified open set are fixed to zero.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {ψ : E → EReal} {a M : ℝ}

/-- The real-valued truncation `max (ψ z) a` on `U`, extended by zero outside `U`. -/
def realTruncation (U : Set E) (ψ : E → EReal) (a : ℝ) : E → ℝ :=
  U.indicator fun z => (max (ψ z) (a : EReal)).toReal

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `ψ` plurisubharmonic on `U`, the real truncation at a point of `U` is the extended-real
number `max (ψ z) a`. -/
theorem IsPSHOn.realTruncation_eq (h : IsPSHOn ψ U) (a : ℝ) {z : E} (hz : z ∈ U) :
    (realTruncation U ψ a z : EReal) = max (ψ z) (a : EReal) := by
  simp only [realTruncation, indicator_of_mem hz]
  apply EReal.coe_toReal
  · exact ne_of_lt (max_lt (h.2.1 z hz) (EReal.coe_lt_top a))
  · exact ne_of_gt (lt_of_lt_of_le (by simp) (le_max_right (ψ z) (a : EReal)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The real truncation of a plurisubharmonic function on `U` is plurisubharmonic on `U`. -/
theorem IsPSHOn.realTruncation_psh (h : IsPSHOn ψ U) (a : ℝ) :
    IsPSHOn (fun z => (realTruncation U ψ a z : EReal)) U := by
  have hmax : IsPSHOn (ψ ⊔ fun _ => (a : EReal)) U :=
    h.sup (isPSHOn_const (a : EReal) (EReal.coe_lt_top a) U)
  apply hmax.congr
  intro z hz
  exact (h.realTruncation_eq a hz).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a point of `U` where `ψ ≤ M`, the real truncation from below by `a ≤ M` is at most `M`. -/
theorem IsPSHOn.realTruncation_le (h : IsPSHOn ψ U) {z : E} (hz : z ∈ U)
    (hM : ψ z ≤ (M : EReal)) (ha : a ≤ M) : realTruncation U ψ a z ≤ M := by
  have he := h.realTruncation_eq a hz
  have hh : (realTruncation U ψ a z : EReal) ≤ (M : EReal) := by
    rw [he]
    exact max_le hM (by exact_mod_cast ha)
  exact_mod_cast hh

omit [MeasurableSpace E] [BorelSpace E] in
/-- If a plurisubharmonic function on `U` has a real upper bound there, then its real truncation
is bounded on the whole space. -/
theorem IsPSHOn.realTruncation_bounded (h : IsPSHOn ψ U) (a : ℝ)
    (hM : ∀ z ∈ U, ψ z ≤ (M : EReal)) :
    ∃ C : ℝ, ∀ z, ‖realTruncation U ψ a z‖ ≤ C := by
  refine ⟨|a| + |max a M|, ?_⟩
  intro z
  by_cases hz : z ∈ U
  · have hlo : a ≤ realTruncation U ψ a z := by
      have he := h.realTruncation_eq a hz
      have hh : (a : EReal) ≤ (realTruncation U ψ a z : EReal) := by
        rw [he]
        exact le_max_right _ _
      exact_mod_cast hh
    have hhi : realTruncation U ψ a z ≤ max a M :=
      h.realTruncation_le hz ((hM z hz).trans (by exact_mod_cast (le_max_right a M)))
        (le_max_left a M)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le a, abs_nonneg (max a M)]
    · linarith [le_abs_self (max a M), abs_nonneg a]
  · simp only [realTruncation, indicator_of_notMem hz, norm_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The real truncation of a plurisubharmonic function on an open set is Borel measurable on the
whole space. -/
theorem IsPSHOn.realTruncation_measurable (h : IsPSHOn ψ U) (hU : IsOpen U)
    (a : ℝ) : Measurable (realTruncation U ψ a) := by
  have hm : Measurable (fun z : U => ψ z) :=
    (upperSemicontinuous_restrict_iff.mpr h.1).measurable
  obtain ⟨g, hg, hge⟩ :=
    (MeasurableEmbedding.subtypeVal hU.measurableSet).exists_measurable_extend hm (fun _ => ⟨0⟩)
  have hreal : Measurable (fun z => (max (g z) (a : EReal)).toReal) :=
    (hg.max measurable_const).ereal_toReal
  have hind := hreal.indicator hU.measurableSet
  convert hind using 1
  ext z
  by_cases hz : z ∈ U
  · have he : g z = ψ z := congrFun hge ⟨z, hz⟩
    simp [realTruncation, hz, he]
  · simp [realTruncation, hz]

end KahlerExtension
