module

public import KahlerExtension.OhsawaTakegoshi.WeightedBound
public import KahlerExtension.OhsawaTakegoshi.LocalFamily
public import KahlerExtension.OhsawaTakegoshi.WeightedFatou

/-!
# Compactness hypotheses for lower truncations

In Remark 2.4 the upper bounds for the truncated weights can be chosen
on common neighborhoods even at poles.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {F : ℕ → E → ℂ} {φ : E → EReal} {A : ℝ≥0∞}

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- For f continuous and φ upper semicontinuous on the open set D, the weighted density of f with
weight φ is almost everywhere measurable on D. -/
theorem aemeasurable_weightedDensity {f : E → ℂ} (hD : IsOpen D)
    (hf : ContinuousOn f D) (hφ : UpperSemicontinuousOn φ D) :
    AEMeasurable (fun z => weightedDensity (f z) (φ z)) (μ.restrict D) := by
  have hmF : Measurable (fun z : D => f z) := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hmφ : Measurable (fun z : D => φ z) := (upperSemicontinuous_restrict_iff.mpr hφ).measurable
  obtain ⟨g, hg, hge⟩ := (MeasurableEmbedding.subtypeVal hD.measurableSet).exists_measurable_extend hmF (fun _ => ⟨0⟩)
  obtain ⟨p, hp, hpe⟩ := (MeasurableEmbedding.subtypeVal hD.measurableSet).exists_measurable_extend hmφ (fun _ => ⟨0⟩)
  have hmeas : Measurable (fun z => weightedDensity (g z) (p z)) := by
    unfold weightedDensity
    exact (hg.norm.pow_const 2).ennreal_ofReal.mul hp.neg.ereal_exp
  apply hmeas.aemeasurable.congr
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  have hg' := congrFun hge ⟨z, hz⟩
  have hp' := congrFun hpe ⟨z, hz⟩
  change g z = f z at hg'
  change p z = φ z at hp'
  change weightedDensity (g z) (p z) = weightedDensity (f z) (φ z)
  rw [hg', hp']

/-- Let φ be plurisubharmonic on the open set D and Fₙ holomorphic on D. If the weighted
integrals of Fₙ with the truncated weights max (φ, -n) are bounded by one finite A, then the
family is locally bounded on D, also near poles of φ. -/
theorem locallyBoundedFamily_of_truncations (hD : IsOpen D)
    (hf : ∀ n, DifferentiableOn ℂ (F n) D) (hφ : IsPSHOn φ D) (hA : A < ∞)
    (hb : ∀ n, weightedIntegral μ D (F n) (truncateWeight φ n) ≤ A) :
    LocallyBoundedFamily D F := by
  intro x hx
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (hφ.2.1 x hx)
  have hn : {z | φ z < (M : EReal)} ∈ 𝓝 x := by
    have ht := hφ.1 x hx (M : EReal) hM
    rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hx)] at ht
    exact ht
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) hn)
  let r := δ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : ball x (2 * r) ⊆ D := by
    intro z hz
    apply (hδsub ?_).1
    change dist z x < δ
    change dist z x < 2 * r at hz
    dsimp [r] at hz
    linarith
  have hw : ∀ n, ∀ z ∈ ball x (2 * r), truncateWeight φ n z ≤ (max M 0 : ℝ) := by
    intro n z hz
    have hzδ : z ∈ ball x δ := by
      change dist z x < δ
      change dist z x < 2 * r at hz
      dsimp [r] at hz
      linarith
    have hφM : φ z ≤ (M : EReal) := le_of_lt (hδsub hzδ).2
    unfold truncateWeight
    apply max_le
    · exact hφM.trans (by exact_mod_cast le_max_left M 0)
    · exact_mod_cast (show -(n : ℝ) ≤ max M 0 by have h := le_max_right M 0; have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  obtain ⟨C, hC⟩ := norm_bound_of_weightedIntegral hr hsub hf hw hA hb
  exact ⟨r, hr, (ball_subset_ball (by linarith : r ≤ 2 * r)).trans hsub, C, hC⟩

end KahlerExtension
