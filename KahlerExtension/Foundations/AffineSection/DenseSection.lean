module

public import KahlerExtension.Foundations.Pluripolar.SectionPole

/-!
# Almost every translated section reaches the whole patch

For the planar use of Lemma 3.3 one first fixes a direction.
Outside a null set of translates the original domain is dense
in the pulled-back ambient open set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D G : Set E}

/-- Let `G` be open and let G \ `D` be a Lebesgue null set. For a fixed complex subspace `P` and
almost every translation `y` in the orthogonal complement of `P`, the section of `G` by `y + P` lies
in the closure, taken in `P`, of the section of `D`. -/
theorem dense_section_ae (hG : IsOpen G) (hn : complexVolume E (G \ D) = 0)
    (P : Submodule ℂ E) :
    ∀ᵐ y ∂complexVolume ↥(Pᗮ), (sectionMap y.val P.subtypeₗᵢ ⁻¹' G) ⊆
      closure (sectionMap y.val P.subtypeₗᵢ ⁻¹' D) := by
  have hae : ∀ᵐ z ∂complexVolume E, z ∉ G \ D := by
    rw [ae_iff]
    have heq : {z | ¬ z ∉ G \ D} = G \ D := by ext z; simp
    rw [heq]
    exact hn
  have hprod := (orthogonal_sum_preserving P).quasiMeasurePreserving.ae hae
  have hsections := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hsections] with y hy
  let Q := sectionMap y.val P.subtypeₗᵢ
  let V : Set P := Q ⁻¹' G \ closure (Q ⁻¹' D)
  have hQ : Continuous Q := (sectionMap_isometry y.val P.subtypeₗᵢ).continuous
  have hpre : IsOpen (Q ⁻¹' G) := hQ.isOpen_preimage G hG
  have hV : IsOpen V := IsOpen.inter hpre isClosed_closure.isOpen_compl
  have hz : complexVolume P V = 0 := by
    apply measure_mono_null _ (show complexVolume P (Q ⁻¹' (G \ D)) = 0 from ?_)
    · intro z hz
      exact ⟨hz.1, fun h => hz.2 (subset_closure h)⟩
    · have ha : ∀ᵐ z ∂complexVolume P, z ∉ Q ⁻¹' (G \ D) := by
        filter_upwards [hy] with z hz
        simpa [Q, sectionMap] using hz
      rw [ae_iff] at ha
      have heq : {z | ¬ z ∉ Q ⁻¹' (G \ D)} = Q ⁻¹' (G \ D) := by ext z; simp
      rw [heq] at ha
      exact ha
  have hempty : V = ∅ := hV.eq_empty_of_measure_zero hz
  intro z hz
  by_contra hzc
  have : z ∈ V := ⟨hz, hzc⟩
  rw [hempty] at this
  exact this

end KahlerExtension
