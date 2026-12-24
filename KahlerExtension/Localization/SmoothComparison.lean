module

public import KahlerExtension.Localization.MixedStep
public import KahlerExtension.Localization.MixedSymmetry
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Comparison of two smooth Monge–Ampère densities

The smooth comparison needed in Proposition 4.1 follows by applying
the mixed inequality twice. The lower coefficient is squared.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {w g f : E → ℝ} {c : ℝ} {u : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Let u and w be bounded smooth plurisubharmonic tests on S, and let f ≥ 0 be a C² function
with compact support in S whose differential is at each point of its support a nonnegative
multiple of dg. If c ≥ 0 and c times the Levi form of w is at most the sum of the Levi forms of g
and u on S, then c² times the integral of f against the Monge–Ampère density of w is at most the
integral of f against that of u. -/
theorem smooth_ma_comparison (hu : IsUnitLeviTest S u) (hw : IsUnitLeviTest S w)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hf0 : ∀ z, 0 ≤ f z) (hs : tsupport f ⊆ S)
    (hg : ContDiff ℝ 2 g) (hc : 0 ≤ c)
    (hfg : ∀ z ∈ tsupport f, ∃ t : ℝ, 0 ≤ t ∧ fderiv ℝ f z = t • fderiv ℝ g z)
    (hl : ∀ z ∈ S, ∀ v, c * leviValue w z v ≤ leviValue g z v + leviValue u z v)
    (a b : E) :
    c ^ 2 * (∫ z, f z * planeMongeAmpere w a b z ∂μ) ≤
      ∫ z, f z * planeMongeAmpere u a b z ∂μ := by
  have hsu := smoothLeviField_spec hu.1
  have hsw := smoothLeviField_spec hw.1
  have hposu (z : E) (hz : z ∈ tsupport f) (v : E) :
      0 ≤ formValue (smoothLeviField u z) v := by
    rw [hsu.2.2.1]
    exact (hu.2 z (hs hz)).2 v
  have hposw (z : E) (hz : z ∈ tsupport f) (v : E) :
      0 ≤ formValue (smoothLeviField w z) v := by
    rw [hsw.2.2.1]
    exact (hw.2 z (hs hz)).2 v
  have hlow (z : E) (hz : z ∈ tsupport f) (v : E) := hl z (hs hz) v
  have h₁ := mixed_comparison_step (μ := μ) hsu.1 hsu.2.1 hposu hf hfc hf0 hg
    (hu.1.of_le (by simp)) (hw.1.of_le (by simp)) hfg hlow a b
  have h₂ := mixed_comparison_step (μ := μ) hsw.1 hsw.2.1 hposw hf hfc hf0 hg
    (hu.1.of_le (by simp)) (hw.1.of_le (by simp)) hfg hlow a b
  have heq : (∫ z, f z * planeLevi (smoothLeviField u z) a b w z ∂μ) =
      ∫ z, f z * planeLevi (smoothLeviField w z) a b u z ∂μ := by
    apply integral_congr_ae
    filter_upwards with z
    rw [smooth_mixed_symmetry hu.1 hw.1]
  change c * (∫ z, f z * planeLevi (smoothLeviField w z) a b w z ∂μ) ≤ _ at h₂
  change c ^ 2 * (∫ z, f z * planeLevi (smoothLeviField w z) a b w z ∂μ) ≤
    ∫ z, f z * planeLevi (smoothLeviField u z) a b u z ∂μ
  rw [heq] at h₁
  have hh := mul_le_mul_of_nonneg_left h₂ hc
  nlinarith

end KahlerExtension
