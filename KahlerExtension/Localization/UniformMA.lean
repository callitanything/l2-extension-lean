module

public import KahlerExtension.Localization.MAEnergy
public import KahlerExtension.Localization.CLNPlane
public import KahlerExtension.Localization.MAFormula
public import KahlerExtension.Localization.MetricBudget

/-!
# Decay of the tested Monge–Ampère mass

The two bounds in (4.2) give decay at rate 2 to the power -n
in Proposition 4.1 before taking any potential limit. The bound
is uniform over all smooth potentials satisfying the support conditions.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {a b : E}
  {γ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Decay of the Monge–Ampère mass near the complement of D. For fixed cutoffs θ and γ, a compact
F ⊆ D and an orthonormal frame a, b, there is one C ≥ 0 such that the integral of θ (1 - χ) times
the density of u is at most 2⁻ⁿ C for every n, every cutoff χ of index n that equals one on F,
and every smooth u satisfying the following. On the support of γ it has values in [0, 1] and
nonnegative Levi form, and its support meets that of θ only in D and that of dθ only in F. -/
theorem uniform_ma_decay (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hθ₀ : ∀ z, 0 ≤ θ z)
    (hF : IsCompact F) (hFD : F ⊆ D)
    (hγ : ContDiff ℝ 2 γ) (hγc : HasCompactSupport γ)
    (hγ0 : ∀ z, 0 ≤ γ z) (hγF : ∀ z ∈ tsupport θ, γ z = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ χ : E → ℝ, IsSmoothCutoff D T n χ →
      (∀ z ∈ F, χ z = 1) →
      ∀ u : E → ℝ, ContDiff ℝ ∞ u → tsupport θ ∩ tsupport u ⊆ D →
      (∀ z ∈ tsupport γ, u z ∈ Icc (0 : ℝ) 1 ∧ ∀ v, 0 ≤ leviValue u z v) →
      tsupport (fderiv ℝ θ) ∩ tsupport u ⊆ F →
      (∫ z, (θ z * (1 - χ z)) * planeMongeAmpere u a b z ∂μ) ≤ ((2 : ℝ) ^ n)⁻¹ * C := by
  obtain ⟨C₁, hC₁, hmetric⟩ := compact_metric_integral (μ := μ) hD hT hc hθ hθc hF hFD a b
  obtain ⟨C₂, hC₂, hsquare⟩ := uniform_square_integral (μ := μ) hθ hθc hγ hγc hγ0 hγF ha hb hab
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro n χ hχ hχF u hu hus huγ ho
  have hsub : tsupport θ ⊆ tsupport γ := by
    intro z hz
    apply subset_tsupport γ
    change γ z ≠ 0
    rw [hγF z hz]
    norm_num
  have hub (z : E) (hz : z ∈ tsupport θ) := huγ z (hsub hz)
  have hmet := hmetric u (hu.of_le (by simp)) hus (fun z hz => (hub z hz).1) ho
  have hsq := hsquare u hu huγ
  have hparts := ma_by_parts (μ := μ) (f := fun x => θ x * (1 - χ x)) hu (hθ.mul (contDiff_const.sub (hχ.1.of_le (by simp))))
    hθc.mul_right a b
  have hpoint (z : E) := ma_energy_bound hu hχ hθ hus hθ₀
    (fun z hz => ⟨(hub z hz).1.1, (hub z hz).2⟩)
    (fun z hz => hχF z (ho hz)) a b z
  let Y : E → ℝ := fun z => θ z * planeLevi (T z) a b u z
  let Z : E → ℝ := fun z => θ z * planeLevi (smoothLeviField u z) a b (fun x => u x ^ 2) z
  have hbound : (∫ z, -planeEnergy (smoothLeviField u z) a b
      (fderiv ℝ (fun x => θ x * (1 - χ x)) z) (fderiv ℝ u z) ∂μ) ≤
      ∫ z, ((2 : ℝ) ^ n)⁻¹ * (Y z + Z z) ∂μ := by
    apply integral_mono hparts.1 ((hmet.1.add hsq.1).const_mul _)
    intro z
    exact hpoint z
  rw [hparts.2.2]
  calc
    _ ≤ ∫ z, ((2 : ℝ) ^ n)⁻¹ * (Y z + Z z) ∂μ := hbound
    _ = ((2 : ℝ) ^ n)⁻¹ * ((∫ z, Y z ∂μ) + ∫ z, Z z ∂μ) := by
      rw [integral_const_mul, integral_add hmet.1 hsq.1]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (C₁ + C₂) := by
      apply mul_le_mul_of_nonneg_left (add_le_add hmet.2 hsq.2)
      positivity

end KahlerExtension
