module

public import KahlerExtension.Foundations.Averages.LocalAverage

/-!
# Integrability of directional tests on the original domain

A compactly supported test stays in the region of local boundedness.
The representative of the weight off that region is arbitrary.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {g : E → ℝ} {U : Set E} {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {φ : ℝ → ℝ}

/-- Let u ≥ 0 be plurisubharmonic on the open set `U`, let φ be continuous, and let g be C¹ with
compact support in `U`. Then φ(u) times the derivative of g in the direction v is integrable. The
values of u outside `U` are irrelevant. -/
theorem psh_pair_integrable (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z)
    (hφ : Continuous φ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hs : tsupport g ⊆ U) (v : E) :
    Integrable (fun z => φ (u z) * fderiv ℝ g z v) μ := by
  obtain ⟨A, hA, hAb⟩ := hu.compact_bound hgc hs
  let t : E → ℝ := realTruncation U (fun z => (u z : EReal)) 0
  have ht : Measurable t := hu.realTruncation_measurable hU 0
  have hteq (z : E) (hz : z ∈ U) : t z = u z := by
    have hh := hu.realTruncation_eq 0 hz
    change (t z : EReal) = max (u z : EReal) (0 : EReal) at hh
    have hn : (0 : EReal) ≤ (u z : EReal) := by exact_mod_cast h0 z hz
    rw [max_eq_left hn] at hh
    exact_mod_cast hh
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) A)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hd : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdi : IntegrableOn (fun z => fderiv ℝ g z v) (tsupport g) μ :=
    hd.continuousOn.integrableOn_compact hgc
  have hm : AEStronglyMeasurable (fun z => φ (t z)) (μ.restrict (tsupport g)) :=
    (hφ.measurable.comp ht).aestronglyMeasurable
  have hb : ∀ᵐ z ∂μ.restrict (tsupport g), ‖φ (t z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hgc.measurableSet] with z hz
    rw [hteq z (hs hz)]
    apply hC
    refine ⟨h0 z (hs hz), ?_⟩
    exact_mod_cast hAb z hz
  have hi : IntegrableOn (fun z => φ (t z) * fderiv ℝ g z v) (tsupport g) μ :=
    hdi.bdd_mul hm hb
  have hi' : IntegrableOn (fun z => φ (u z) * fderiv ℝ g z v) (tsupport g) μ := by
    apply hi.congr_fun _ hgc.measurableSet
    intro z hz
    change φ (t z) * fderiv ℝ g z v = φ (u z) * fderiv ℝ g z v
    rw [hteq z (hs hz)]
  apply hi'.integrable_of_forall_notMem_eq_zero
  intro z hz
  simp [fderiv_of_notMem_tsupport ℝ hz]

end KahlerExtension
