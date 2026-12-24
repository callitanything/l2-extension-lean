module

public import KahlerExtension.OhsawaTakegoshi.Compose
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Gluing estimates on disjoint open sets

Lemma 2.3 can be used through a flag only when disconnected slices are
allowed. A common finite constant for all components controls their union,
because both weighted masses are sums over the same partition.
-/

public section

noncomputable section

open Set MeasureTheory Topology TopologicalSpace
open scoped NNReal ENNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure E} {ν : Measure S} {D : Set E} {ι : S → E} {φ : E → EReal} {C : ℝ≥0}

/-- If the extension estimate holds with the same constant C on each of countably many pairwise
disjoint open sets, it holds with constant C on their union. The parametrization ι of the section
is only assumed continuous. -/
theorem HasExtensionEstimate.iUnion {α : Type*} [Countable α] {U : α → Set E}
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hι : Continuous ι) (h : ∀ i, HasExtensionEstimate μ ν (U i) ι φ C) :
    HasExtensionEstimate μ ν (⋃ i, U i) ι φ C := by
  classical
  intro f hf hfin
  have hsub (i : α) : ι ⁻¹' U i ⊆ ι ⁻¹' (⋃ i, U i) := preimage_mono (subset_iUnion U i)
  have hex (i : α) := h i f (hf.mono (hsub i))
    (lt_of_le_of_lt (weightedIntegral_mono_set (hsub i)) hfin)
  choose F hF hEq hBound using hex
  let G : E → ℂ := fun x => if hx : x ∈ ⋃ i, U i then F (Classical.choose (mem_iUnion.mp hx)) x else 0
  have hG (i : α) : EqOn G (F i) (U i) := by
    intro x hx
    have hxu : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hx⟩
    have hj := Classical.choose_spec (mem_iUnion.mp hxu)
    have hij : Classical.choose (mem_iUnion.mp hxu) = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (hd hne) hj hx)
    change (if hx : x ∈ ⋃ i, U i then F (Classical.choose (mem_iUnion.mp hx)) x else 0) = F i x
    rw [dite_eq_left hxu, hij]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ((hF i x hi).differentiableAt ((ho i).mem_nhds hi)).congr_of_eventuallyEq
      (Filter.Eventually.mono ((ho i).mem_nhds hi) (hG i)) |>.differentiableWithinAt
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hG i hi).trans (hEq i hi)
  · have hout : weightedIntegral μ (⋃ i, U i) G φ = ∑' i, weightedIntegral μ (U i) (F i) φ := by
      rw [weightedIntegral, lintegral_iUnion (fun i => (ho i).measurableSet) hd]
      apply tsum_congr
      intro i
      unfold weightedIntegral
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (ho i).measurableSet] with x hx
      rw [hG i hx]
    have hin : weightedIntegral ν (ι ⁻¹' (⋃ i, U i)) f (φ ∘ ι) =
        ∑' i, weightedIntegral ν (ι ⁻¹' U i) f (φ ∘ ι) := by
      rw [show ι ⁻¹' (⋃ i, U i) = ⋃ i, ι ⁻¹' U i by simp, weightedIntegral,
        lintegral_iUnion (fun i => ((ho i).preimage hι).measurableSet)
          (fun i j hij => (hd hij).preimage ι)]
      rfl
    rw [hout, hin, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hBound

/-- If the extension estimate holds with constant C on every connected component of the open set
D, it holds with constant C on D. -/
theorem HasExtensionEstimate.of_components [SeparableSpace E] (hD : IsOpen D)
    (hι : Continuous ι)
    (h : ∀ x ∈ D, HasExtensionEstimate μ ν (connectedComponentIn D x) ι φ C) :
    HasExtensionEstimate μ ν D ι φ C := by
  classical
  let T : Set (Set E) := {A | ∃ x ∈ D, A = connectedComponentIn D x}
  let U : T → Set E := fun i => i.1
  have ho : ∀ i, IsOpen (U i) := by
    rintro ⟨A, x, hx, rfl⟩
    exact hD.connectedComponentIn
  have hne : ∀ i, (U i).Nonempty := by
    rintro ⟨A, x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    change z ∈ (i : Set E) at hzi
    change z ∈ (j : Set E) at hzj
    obtain ⟨x, hx, hix⟩ := i.2
    obtain ⟨y, hy, hjy⟩ := j.2
    have heq : (i : Set E) = (j : Set E) := by
      rw [hix, hjy]
      exact (connectedComponentIn_eq (hix ▸ hzi)).trans (connectedComponentIn_eq (hjy ▸ hzj)).symm
    exact hij (Subtype.ext heq)
  let : Countable T := hd.countable_of_isOpen_disjoint ho hne
  have hDunion : (⋃ i : T, U i) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hiy⟩ := i.2
      exact connectedComponentIn_subset D y (hiy ▸ hi)
    · intro hx
      exact mem_iUnion.mpr ⟨⟨connectedComponentIn D x, ⟨x, hx, rfl⟩⟩, mem_connectedComponentIn hx⟩
  have hh : ∀ i : T, HasExtensionEstimate μ ν (U i) ι φ C := by
    rintro ⟨A, x, hx, rfl⟩
    exact h x hx
  rw [← hDunion]
  exact HasExtensionEstimate.iUnion ho hd hι hh

end KahlerExtension
