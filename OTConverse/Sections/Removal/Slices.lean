module

public import KahlerExtension.Foundations.AffineSection.OrthProduct
public import KahlerExtension.Foundations.AffineSection.SupportPull
public import KahlerExtension.Foundations.Weak.BarTransport
public import KahlerExtension.Foundations.Weak.Test
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal coordinates on complex lines

A unit direction and its orthogonal complement split the volume into the product of line
volume and transverse volume. Fubini gives the required square-integrability on almost every
line.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal InnerProductSpace

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal slicing by an isometric complex line preserves intrinsic volume. -/
theorem complex_line_slicing_preserving (L : ℂ →ₗᵢ[ℂ] E) :
    let P := L.range
    MeasurePreserving (fun z : (Pᗮ : Submodule ℂ E) × ℂ => (z.1 : E) + L z.2)
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ℂ)) (complexVolume E) := by
  let P := L.range
  have hL : MeasurePreserving L.equivRange (complexVolume ℂ) (complexVolume P) := by
    simpa using complexVolume_preserving (0 : P) L.equivRange
  have hp := (MeasurePreserving.id (complexVolume ↥(Pᗮ))).prod hL
  have hs := (orthogonal_sum_preserving P).comp hp
  convert hs using 1
  funext z
  simp

/-- A square-integrable function has square-integrable restrictions to almost every parallel
complex line over a fixed compact set. -/
theorem square_integrable_line_slices (L : ℂ →ₗᵢ[ℂ] E) {C D B : Set E} {f : E → ℂ}
    (hC : IsCompact C) (hCB : C ⊆ B) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume E) D B f) :
    let P := L.range
    ∀ᵐ y : ↥(Pᗮ) ∂complexVolume ↥(Pᗮ),
      (∫⁻ t in (sectionMap (y : E) L ⁻¹' C) ∩ (sectionMap (y : E) L ⁻¹' D),
        ENNReal.ofReal (‖f (sectionMap (y : E) L t)‖ ^ 2) ∂complexVolume ℂ) < ∞ := by
  let P := L.range
  let T : ↥(Pᗮ) × ℂ → E := fun z => (z.1 : E) + L z.2
  let q : E → ℝ := (C ∩ D).indicator (fun z => ‖f z‖ ^ 2)
  have hq : Integrable q (complexVolume E) :=
    (integrable_indicator_iff (hC.measurableSet.inter hD.measurableSet)).2
      (hi.integrableOn_sq hD hf.continuousOn hC hCB)
  have hprod : Integrable (q ∘ T) ((complexVolume ↥(Pᗮ)).prod (complexVolume ℂ)) :=
    (complex_line_slicing_preserving L).integrable_comp_of_integrable hq
  have hae := hprod.prod_right_ae
  dsimp only
  filter_upwards [hae] with y hy
  have hnonneg (t : ℂ) : 0 ≤ q (T (y, t)) := by
    by_cases ht : T (y, t) ∈ C ∩ D
    · simp [q, ht]
    · simp [q, ht]
  have hfin := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).1 hy.hasFiniteIntegral
  have hm : MeasurableSet ((sectionMap (y : E) L ⁻¹' C) ∩ (sectionMap (y : E) L ⁻¹' D)) :=
    (hC.measurableSet.inter hD.measurableSet).preimage (sectionMap_isometry (y : E) L).continuous.measurable
  have he : (fun t : ℂ => ENNReal.ofReal (q (T (y, t)))) =
      ((sectionMap (y : E) L ⁻¹' C) ∩ (sectionMap (y : E) L ⁻¹' D)).indicator
        (fun t => ENNReal.ofReal (‖f (sectionMap (y : E) L t)‖ ^ 2)) := by
    funext t
    have htEq : T (y, t) = sectionMap (y : E) L t := rfl
    by_cases ht : sectionMap (y : E) L t ∈ C ∩ D
    · have ht' : t ∈ (sectionMap (y : E) L ⁻¹' C) ∩ (sectionMap (y : E) L ⁻¹' D) := ht
      rw [show q (T (y, t)) = ‖f (sectionMap (y : E) L t)‖ ^ 2 by
        simp [q, htEq, ht], indicator_of_mem ht']
    · have ht' : t ∉ (sectionMap (y : E) L ⁻¹' C) ∩ (sectionMap (y : E) L ⁻¹' D) := ht
      rw [show q (T (y, t)) = 0 by simp [q, htEq, ht], indicator_of_notMem ht']
      simp
  rw [he, lintegral_indicator hm] at hfin
  exact hfin

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A compact subset of an open ball lies in a strictly smaller concentric ball. -/
theorem compact_inside_smaller_ball {x : E} {r : ℝ} (hr : 0 < r)
    {C : Set E} (hC : IsCompact C) (hCr : C ⊆ ball x r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ C ⊆ ball x s := by
  by_cases hne : C.Nonempty
  · obtain ⟨y, hyC, hymax⟩ := hC.exists_isMaxOn hne
      (continuous_id.dist (continuous_const : Continuous (fun _ : E => x))).continuousOn
    have hyr : dist y x < r := hCr hyC
    let s := (max (dist y x) 0 + r) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith [le_max_right (dist y x) 0]
    have hsr : s < r := by
      dsimp [s]
      have hh : max (dist y x) 0 < r := max_lt hyr hr
      linarith
    refine ⟨s, hs0, hsr, ?_⟩
    intro z hz
    have hdist : dist z x ≤ dist y x := hymax hz
    have hm := le_max_left (dist y x) 0
    change dist z x < s
    dsimp [s]
    linarith
  · have he : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨r / 2, by positivity, by linarith, ?_⟩
    rw [he]
    exact empty_subset _

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The inverse image of a convex set under an affine complex line is convex over the reals. -/
theorem convex_line_preimage (L : ℂ →ₗᵢ[ℂ] E) (a : E) {B : Set E}
    (hB : Convex ℝ B) : Convex ℝ (sectionMap a L ⁻¹' B) := by
  intro x hx y hy p q hp hq hpq
  have hh := hB hx hy hp hq hpq
  have he : sectionMap a L (p • x + q • y) =
      p • sectionMap a L x + q • sectionMap a L y := by
    have hL (t : ℝ) (w : ℂ) : L (t • w) = t • L w :=
      (L.toContinuousLinearMap.restrictScalars ℝ).map_smul t w
    simp only [sectionMap, map_add, hL, smul_add]
    have ha : p • a + q • a = a := by rw [← add_smul, hpq, one_smul]
    calc
      a + (p • L x + q • L y) = (p • a + q • a) + (p • L x + q • L y) := by rw [ha]
      _ = p • a + p • L x + (q • a + q • L y) := by abel
  simpa only [mem_preimage, he] using hh

end OTConverse
