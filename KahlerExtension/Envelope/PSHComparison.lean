module

public import KahlerExtension.Envelope.CousinDivision
public import KahlerExtension.Foundations.Plurisubharmonic.DeficitLsc
public import KahlerExtension.Foundations.Plurisubharmonic.MeanBound
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Comparison with the plurisubharmonic functions of PaperLib

The library states its theorems with its own predicates `IsPSHOn` and `IsPseudoconvex`. The
vendored results use `Complex.IsPlurisubharmonicOn` and `Complex.IsPseudoconvex` of PaperLib.
This module proves that the two pairs of predicates are equivalent. The proofs of the main
theorems use only the implication `IsPSHOn.toComplex` for continuous functions. The
equivalence is recorded for readers who know the definitions of PaperLib.
-/

public section

noncomputable section

open Set MeasureTheory Metric Topology
open scoped ENNReal

namespace KahlerExtension

/-- The probability Haar measure on the circle is the image of normalized Lebesgue measure on
(0, 2π] under the exponential map. -/
theorem circleLaw_eq_map_exp :
    circleLaw = (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map Circle.exp := by
  have he : MeasurableEmbedding (fun z : Circle => (z : ℂ)) :=
    MeasurableEmbedding.subtypeVal
      (show MeasurableSet (sphere (0 : ℂ) 1) from isClosed_sphere.measurableSet)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure ((ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map Circle.exp) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top _ _)
  apply he.map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map he.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map he.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      circleLaw_integral_eq_circleAverage f.continuous.continuousOn, integral_smul_measure,
      integral_map (f := fun a : Circle => f (a : ℂ)) Circle.exp.continuous.measurable.aemeasurable
        (f.continuous.comp continuous_subtypeVal).aestronglyMeasurable,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le, Real.circleAverage,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp [circleMap_zero, Circle.coe_exp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {φ : E → EReal}

/-- For an upper semicontinuous function on `U` and a closed disc in `U`, the integral of the
deficit over the circle with respect to `circleLaw` is the normalized integral over the angle.
The function may take the value -∞. -/
theorem lintegral_circleLaw_deficit (hu : UpperSemicontinuousOn φ U) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U) (M : ℝ) :
    (∫⁻ a : Circle, deficit M φ (x + (a : ℂ) • v) ∂circleLaw) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), deficit M φ (x + circleMap 0 1 θ • v) := by
  let j : Circle → U := fun a => ⟨x + (a : ℂ) • v, hd a (by simp)⟩
  have hc : Continuous j := Continuous.subtype_mk (by fun_prop) _
  have hm : Measurable (fun a : Circle => φ (x + (a : ℂ) • v)) :=
    ((upperSemicontinuous_restrict_iff.mpr hu).comp hc).measurable
  have hm' : Measurable (fun a : Circle => deficit M φ (x + (a : ℂ) • v)) :=
    (measurable_const.sub hm).ereal_toENNReal
  rw [circleLaw_eq_map_exp, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hm' Circle.exp.continuous.measurable]
  simp [circleMap_zero, Circle.coe_exp]

/-- The submean inequality in `IsPSHOn` asks for an upper bound `M` on the closed disc. A bound on
the circle alone suffices. -/
theorem IsPSHOn.lintegral_deficit_le_of_circle (h : IsPSHOn φ U) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U) {M : ℝ}
    (hb : ∀ a : Circle, φ (x + (a : ℂ) • v) ≤ M) :
    (∫⁻ a : Circle, deficit M φ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M φ x := by
  have hcompact : IsCompact ((fun a : ℂ => x + a • v) '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image (by fun_prop)
  have hs : (fun a : ℂ => x + a • v) '' closedBall (0 : ℂ) 1 ⊆ U := by
    rintro _ ⟨a, ha, rfl⟩
    exact hd a (by simpa using ha)
  obtain ⟨B, _, hB⟩ := h.compact_bound hcompact hs
  let K := max B M
  have hk : ∀ a : ℂ, ‖a‖ ≤ 1 → φ (x + a • v) ≤ (K : EReal) :=
    fun a ha => (hB _ ⟨a, by simpa using ha, rfl⟩).trans
      (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have hi := h.2.2 x v hd K hk
  have hKM : 0 ≤ K - M := sub_nonneg.mpr (le_max_right _ _)
  have hshift (z : E) (hz : φ z ≤ M) :
      deficit K φ z = deficit M φ z + ENNReal.ofReal (K - M) := by
    simpa only [deficit, add_sub_cancel] using deficit_add_const hKM hz
  have hcirc : (fun a : Circle => deficit K φ (x + (a : ℂ) • v)) =
      fun a : Circle => deficit M φ (x + (a : ℂ) • v) + ENNReal.ofReal (K - M) :=
    funext fun a => hshift _ (hb a)
  rw [hcirc, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hi
  have hx : φ x ≤ M := by
    by_contra! he
    have hz : φ x ≤ (K : EReal) := by simpa using hk 0 (by simp)
    have hl := deficit_lt_deficit he hz
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal] at hl
    exact hl.not_ge (le_add_self.trans hi)
  rw [hshift x hx] at hi
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hi

/-- Plurisubharmonicity in the sense of this library is equivalent to plurisubharmonicity in the
sense of PaperLib, for every function with values in the extended reals. -/
theorem isPSHOn_iff_isPlurisubharmonicOn : IsPSHOn φ U ↔ Complex.IsPlurisubharmonicOn φ U := by
  constructor
  · intro h
    refine ⟨h.2.1, h.1, ?_⟩
    intro x _ v hdisc M hM
    have hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U :=
      fun a ha => hdisc ⟨a, by simpa using ha, rfl⟩
    have hb : ∀ a : Circle, φ (x + (a : ℂ) • v) ≤ M := by
      intro a
      have ha : a ∈ Circle.exp '' Ioc (0 : ℝ) (2 * Real.pi) := by
        have he := Circle.periodic_exp.image_Ioc Real.two_pi_pos 0
        rw [zero_add] at he
        rw [he]
        exact Circle.exp_surjective a
      obtain ⟨t, ht, rfl⟩ := ha
      simpa [circleMap_zero, Circle.coe_exp] using hM t ht
    exact (lintegral_circleLaw_deficit h.1 x v hd M).symm.trans_le
      (h.lintegral_deficit_le_of_circle x v hd hb)
  · intro h
    refine ⟨h.2.1, h.1, ?_⟩
    intro x v hd M hM
    rw [lintegral_circleLaw_deficit h.2.1 x v hd M]
    apply h.2.2 x (by simpa using hd 0 (by simp)) v _ M
    · exact fun θ _ => hM _ (by simp [norm_circleMap_zero])
    · rintro _ ⟨a, ha, rfl⟩
      exact hd a (by simpa using ha)

/-- Pseudoconvexity in the sense of this library is equivalent to pseudoconvexity in the sense of
PaperLib. -/
theorem isPseudoconvex_iff_complex : IsPseudoconvex U ↔ Complex.IsPseudoconvex U := by
  simp only [IsPseudoconvex, Complex.IsPseudoconvex,
    isPSHOn_iff_isPlurisubharmonicOn]

end KahlerExtension
