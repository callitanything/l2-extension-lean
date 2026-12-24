module

public import KahlerExtension.Foundations.Averages.LocalAverage
public import KahlerExtension.Foundations.Averages.ScalarParts

/-!
# The Levi sign before crossing the defect

The compact support of the test allows a sequence of smooth
approximations specific to it, as in Lemma 3.4(a).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {u : E → ℝ}

/-- The distributional Levi sign tested in each constant direction. The local integrability of
`u` is not part of the definition. It is a separate hypothesis where the predicate is used. -/
def HasWeakLevi (N : Set E) (u : E → ℝ) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ N →
    (∀ z, 0 ≤ g z) → ∀ v : E, 0 ≤ ∫ z, u z * leviValue g z v ∂complexVolume E

/-- A nonnegative real plurisubharmonic function on an open set has nonnegative Levi form in the
sense of distributions. -/
theorem weak_levi_of_nonnegative (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z) : HasWeakLevi U u := by
  intro g hg hgc hs hg0 v
  obtain ⟨f, B, hf, _, hlim⟩ := local_averages hU hu h0 hgc hs
  let t : E → ℝ := fun z => leviValue g z v
  have ht : Continuous t := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : E => (x, v)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : E × E => leviValue g q.1 q.2) ∘ (fun x : E => (x, v))) z
    exact ContinuousAt.comp (f := fun x : E => (x, v)) (x := z)
      (leviValue_continuousAt (p := z) hg.contDiffAt v) hp
  have htzero (z : E) (hz : z ∉ tsupport g) : t z = 0 := by
    have hd : z ∉ tsupport (fderiv ℝ g) := fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
    have he := fderiv_of_notMem_tsupport ℝ hd
    simp [t, leviValue, secondReal, he]
  have hbound : Integrable (fun z => |B| * |t z|) ((complexVolume E).restrict (tsupport g)) :=
    (ht.abs.continuousOn.integrableOn_compact hgc).const_mul |B|
  have hstrong (n : ℕ) : AEStronglyMeasurable (fun z => f n z * t z)
      ((complexVolume E).restrict (tsupport g)) :=
    ((hf n).1.continuous.mul ht).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂(complexVolume E).restrict (tsupport g),
      ‖f n z * t z‖ ≤ |B| * |t z| := by
    filter_upwards [ae_restrict_mem hgc.measurableSet] with z hz
    have hh := (hf n).2 z hz
    have hf0 : 0 ≤ f n z := (h0 z (hs hz)).trans hh.1
    have hfB : |f n z| ≤ |B| := by
      rw [abs_of_nonneg hf0]
      exact hh.2.1.trans (le_abs_self B)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hfB (abs_nonneg _)
  have hpoint : ∀ᵐ z ∂(complexVolume E).restrict (tsupport g),
      Tendsto (fun n => f n z * t z) atTop (𝓝 (u z * t z)) := by
    filter_upwards [ae_restrict_mem hgc.measurableSet] with z hz
    exact (hlim z hz).mul_const (t z)
  have hconv := tendsto_integral_of_dominated_convergence (fun z => |B| * |t z|)
    hstrong hbound hdom hpoint
  have hpos (n : ℕ) : 0 ≤ ∫ z in tsupport g, f n z * t z ∂complexVolume E := by
    have heq : (∫ z in tsupport g, f n z * t z ∂complexVolume E) =
        ∫ z, f n z * t z ∂complexVolume E := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp [htzero z hz]
    rw [heq, ← integral_levi_parts (μ := complexVolume E) ((hf n).1.of_le (by simp)) hg hgc v]
    apply integral_nonneg
    intro z
    by_cases hz : z ∈ tsupport g
    · exact mul_nonneg (hg0 z) ((hf n).2 z hz |>.2.2 v)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlimit : 0 ≤ ∫ z in tsupport g, u z * t z ∂complexVolume E :=
    ge_of_tendsto hconv (Filter.Eventually.of_forall hpos)
  have heq : (∫ z in tsupport g, u z * t z ∂complexVolume E) =
      ∫ z, u z * t z ∂complexVolume E := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [htzero z hz]
  rwa [heq] at hlimit

end KahlerExtension
