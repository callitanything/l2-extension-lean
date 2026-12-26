module

public import OTConverse.Plane.LogBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# A Cauchy transform that cannot extend to an entire function

For the obstruction in Theorem 3.4 it suffices to rule out an entire extension
from the full complement of a compact set. The estimate at infinity and
Liouville's theorem do this directly.
-/

public section

noncomputable section

open Set Filter Topology Metric MeasureTheory KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {K : Set ℂ} {μ : Measure K} [IsProbabilityMeasure μ]

private theorem integrable_kernel (hK : IsCompact K) {z : ℂ} (hz : z ∉ K) :
    Integrable (fun a : K => (z - a.val)⁻¹) μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun a : K => (z - a.val)⁻¹) :=
    (continuous_const.sub continuous_subtypeVal).inv₀ fun a =>
      sub_ne_zero.mpr fun (h : z = a.val) => hz (h.symm ▸ a.property)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem differentiable_cauchy (hK : IsCompact K) :
    DifferentiableOn ℂ (fun z => ∫ a : K, (z - a.val)⁻¹ ∂μ) Kᶜ := by
  intro z hz
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
  have hr' := half_pos hr
  have hs (a : K) (w : ℂ) (hw : w ∈ ball z (r / 2)) : r / 2 ≤ ‖w - a.val‖ := by
    have ha : r ≤ dist a.val z := le_of_not_gt fun ha => h ha a.property
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle a.val w z, mem_ball.mp hw]
  let F (w : ℂ) (a : K) := (w - a.val)⁻¹
  let F' (w : ℂ) (a : K) := -(1 : ℂ) / (w - a.val) ^ 2
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ := by
    apply Measurable.aestronglyMeasurable
    unfold F
    fun_prop
  have hm' : AEStronglyMeasurable (F' z) μ := by
    apply Measurable.aestronglyMeasurable
    unfold F'
    fun_prop
  have hb (a : K) (w : ℂ) (hw : w ∈ ball z (r / 2)) : ‖F' w a‖ ≤ ((r / 2) ^ 2)⁻¹ := by
    simp only [F', norm_div, norm_pow, norm_neg, norm_one, one_div]
    exact inv_anti₀ (sq_pos_of_pos hr') (pow_le_pow_left₀ hr'.le (hs a w hw) 2)
  have hd (a : K) (w : ℂ) (hw : w ∈ ball z (r / 2)) : HasDerivAt (fun x => F x a) (F' w a) w :=
    ((hasDerivAt_id' w).sub_const a.val).fun_inv (norm_pos_iff.mp (hr'.trans_le (hs a w hw)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (ball_mem_nhds z hr') (Eventually.of_forall hm)
    (integrable_kernel hK hz) hm' (Eventually.of_forall hb)
    (integrable_const _) (Eventually.of_forall hd)).2.differentiableAt.differentiableWithinAt

private theorem norm_cauchy (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ K, ‖x‖ ≤ R) {z : ℂ} (hz : 3 * R ≤ ‖z‖) :
    ‖z * (∫ a : K, (z - a.val)⁻¹ ∂μ) - 1‖ ≤ 1 / 2 := by
  have hn : z ∉ K := fun h => by linarith [hb z h]
  have h (a : K) : ‖z * (z - a.val)⁻¹ - 1‖ ≤ 1 / 2 := by
    have ha := hb a.val a.property
    have hpos : 0 < ‖z - a.val‖ := by linarith [norm_sub_norm_le z a.val]
    rw [← div_eq_mul_inv, div_sub_one (norm_pos_iff.mp hpos), sub_sub_cancel,
      norm_div, div_le_iff₀ hpos]
    linarith [norm_sub_norm_le z a.val]
  have he : (∫ a : K, z * (z - a.val)⁻¹ - 1 ∂μ) =
      z * (∫ a : K, (z - a.val)⁻¹ ∂μ) - 1 := by
    rw [integral_sub ((integrable_kernel (μ := μ) hK hn).const_mul z) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [← he]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans (by simp)

/-- A probability measure as in the logarithmic energy estimate gives a locally
square-integrable Cauchy transform with no entire extension from the complement. -/
theorem exists_cauchy {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] {C : ℝ}
    (hμ : ∀ a : K, ∀ δ : ℝ, 0 < δ → -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ ∧
      (∀ U : Set ℂ, Bornology.IsBounded U →
        weightedIntegral (complexVolume ℂ) U f (fun _ => 0) < ∞) ∧
      ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn g f Kᶜ := by
  refine ⟨_, differentiable_cauchy (μ := μ) hK, fun _ hU => cauchy_square_integral hK hμ hU, ?_⟩
  rintro ⟨g, hg, he⟩
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  have hlarge (z : ℂ) (hz : 3 * R ≤ ‖z‖) : ‖z * g z - 1‖ ≤ 1 / 2 := by
    rw [he (show z ∉ K from fun h => by linarith [hb z h])]
    exact norm_cauchy hK hR hb hz
  have hd : Differentiable ℂ (fun z => z * g z) := differentiable_id.mul hg
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (3 * R)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hbound : Bornology.IsBounded (range fun z => z * g z) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max M 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases le_total ‖z‖ (3 * R) with hz | hz
    · exact (hM z (by simpa using hz)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      linarith [norm_sub_norm_le (z * g z) 1, hlarge z hz, norm_one (α := ℂ)]
  let z : ℂ := (3 * R : ℝ)
  have hz : 3 * R ≤ ‖z‖ := by
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have ho : z * g z = 0 := (hd.apply_eq_apply_of_bounded hbound z 0).trans (zero_mul _)
  have hh := hlarge z hz
  rw [ho, zero_sub, norm_neg, norm_one] at hh
  norm_num at hh

end OTConverse
