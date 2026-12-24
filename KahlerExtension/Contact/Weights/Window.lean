module

public import KahlerExtension.Foundations.Plane.Uniform
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact cutoffs for local mass estimates

Choose a single ambient cutoff for Lemma 6.3 and a second cutoff
for a local bound on the support of each directional test.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F U : Set E} {u : E → ℝ}

/-- A compact cutoff, a local upper bound for the input around its
support, and a global upper bound for the Levi form of the cutoff. -/
def IsWeightWindow (U : Set E) (u : E → ℝ) (F : Set E) (ξ : E → ℝ) (M K : ℝ) : Prop :=
  ContDiff ℝ 2 ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ U ∧
  (∀ z, 0 ≤ ξ z) ∧ (∀ z ∈ F, ξ z = 1) ∧
  0 ≤ M ∧ (∃ V, IsOpen V ∧ tsupport ξ ⊆ V ∧ ∀ z ∈ V, u z ≤ M) ∧
  0 ≤ K ∧ ∀ z v, leviValue ξ z v ≤ K * ‖v‖ ^ 2

/-- For a real plurisubharmonic function u on the open set `U` and a compact set `F ⊆ U` there are
a cutoff and constants that form a weight window. -/
theorem exists_weight_window (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (hF : IsCompact F) (hs : F ⊆ U) :
    ∃ ξ : E → ℝ, ∃ M K : ℝ, IsWeightWindow U u F ξ M K := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨O₁, hO₁, hFO₁, hO₁c⟩ := exists_isOpen_superset_and_isCompact_closure hF
  obtain ⟨O₂, hO₂, hFO₂, hO₂U⟩ := hF.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hs)
  let O := O₁ ∩ O₂
  have hO : IsOpen O := hO₁.inter hO₂
  have hFO : F ⊆ O := fun z hz => ⟨hFO₁ hz, hFO₂ hz⟩
  have hOc : IsCompact (closure O) :=
    hO₁c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hOU : closure O ⊆ U := (closure_mono inter_subset_right).trans hO₂U
  obtain ⟨ξ, hξ, hξrange, hξsupp, hξone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (2 : ℕ∞)) hO hF.isClosed hFO
  have hξ2 : ContDiff ℝ 2 ξ := by simpa using hξ
  have hξc : HasCompactSupport ξ := by
    change IsCompact (closure (Function.support ξ))
    rw [hξsupp]
    exact hOc
  have hξs : tsupport ξ ⊆ U := by
    change closure (Function.support ξ) ⊆ U
    rwa [hξsupp]
  obtain ⟨A, hA, hAb⟩ := hu.compact_bound hξc hξs
  let V := U ∩ {z | u z < A + 1}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hlt : (u z : EReal) < ((A + 1 : ℝ) : EReal) := by exact_mod_cast hz.2
    have hh := (upperSemicontinuousWithinAt_iff.mp (hu.1 z hz.1)) _ hlt
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz.1)] at hh
    apply mem_of_superset (inter_mem (hU.mem_nhds hz.1) hh)
    intro y hy
    exact ⟨hy.1, by exact_mod_cast hy.2⟩
  have hξV : tsupport ξ ⊆ V := by
    intro z hz
    refine ⟨hξs hz, ?_⟩
    change u z < A + 1
    have hh : u z ≤ A := by exact_mod_cast hAb z hz
    linarith
  obtain ⟨K, hK0, hK⟩ := compact_levi_bound hξ2 hξc
  refine ⟨ξ, A + 1, K, hξ2, hξc, hξs, ?_, ?_, ?_, ?_, hK0, hK⟩
  · intro z
    exact (hξrange (mem_range_self z)).1
  · intro z hz
    exact (hξone z).mp hz
  · linarith
  · refine ⟨V, hV, hξV, ?_⟩
    intro z hz
    exact hz.2.le

end KahlerExtension
