module

public import KahlerExtension.Foundations.MongeAmpere.SmoothMA
public import KahlerExtension.Localization.LeviBudget
public import KahlerExtension.Foundations.Plane.Stokes

/-!
# The uniform energy bound on an interior compact set

A smooth two-plane case of the Chern–Levine–Nirenberg bound
used in Proposition 4.1. Move both derivatives onto a fixed
cutoff, then apply a scalar bound in each of two directions.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {θ : E → ℝ} {a b : E} {γ : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Let θ and γ be compactly supported C² functions, with γ ≥ 0 equal to one on the support of θ,
and let a, b be orthonormal. There is one C ≥ 0 such that, for every smooth u with values in [0,
1] and nonnegative Levi form on the support of γ, the mixed density of u and u² in the frame a,
b, multiplied by θ, is integrable with integral at most C. -/
theorem uniform_square_integral (hθ : ContDiff ℝ 2 θ)
    (hθc : HasCompactSupport θ) (hγ : ContDiff ℝ 2 γ)
    (hγc : HasCompactSupport γ) (hγ0 : ∀ z, 0 ≤ γ z)
    (hγF : ∀ z ∈ tsupport θ, γ z = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiff ℝ ∞ u →
      (∀ z ∈ tsupport γ, u z ∈ Icc (0 : ℝ) 1 ∧ ∀ v, 0 ≤ leviValue u z v) →
      let Y := fun z => θ z * planeLevi (smoothLeviField u z) a b (fun x => u x ^ 2) z
      Integrable Y μ ∧ (∫ z, Y z ∂μ) ≤ C := by
  obtain ⟨B, hB, hθB⟩ := compact_levi_bound hθ hθc
  obtain ⟨K, hK, hγK⟩ := compact_levi_bound hγ hγc
  let C : ℝ := 8 * B * (4 * K * μ.real (tsupport γ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u hu huγ
  let T := smoothLeviField u
  let Y : E → ℝ := fun z => θ z * planeLevi (T z) a b (fun x => u x ^ 2) z
  let Z : E → ℝ := fun z => u z ^ 2 * planeLevi (T z) a b θ z
  have hspec := smoothLeviField_spec hu
  have hst := plane_stokes (μ := μ) (D := univ) isOpen_univ
    ((hspec.1.of_le (by simp)).contDiffOn) hspec.2.1 hθ ((hu.of_le (by simp)).pow 2)
    (hθc.inter_right (isClosed_tsupport _)) (subset_univ _) a b
  have hYi : Integrable Y μ := by simpa [Y, T] using hst.1
  have hZi : Integrable Z μ := by simpa [Z, T] using hst.2.1
  have hEq : (∫ z, Y z ∂μ) = ∫ z, Z z ∂μ := by simpa [Y, Z, T] using hst.2.2
  have hsub : tsupport θ ⊆ tsupport γ := by
    intro z hz
    apply subset_tsupport γ
    change γ z ≠ 0
    rw [hγF z hz]
    norm_num
  have hcont (v : E) : Continuous (fun z => leviValue u z v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : E => (x, v)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : E × E => leviValue u q.1 q.2) ∘ (fun x : E => (x, v))) z
    exact ContinuousAt.comp (f := fun x : E => (x, v)) (x := z)
      (leviValue_continuousAt (p := z) (hu.of_le (by simp)).contDiffAt v) hp
  have hia : IntegrableOn (fun z => leviValue u z a) (tsupport θ) μ :=
    (hcont a).continuousOn.integrableOn_compact hθc
  have hib : IntegrableOn (fun z => leviValue u z b) (tsupport θ) μ :=
    (hcont b).continuousOn.integrableOn_compact hθc
  have hboundi : IntegrableOn (fun z => 8 * B * (leviValue u z a + leviValue u z b)) (tsupport θ) μ :=
    (hia.add hib).const_mul (8 * B)
  have hpoint (z : E) (hz : z ∈ tsupport θ) : Z z ≤ 8 * B * (leviValue u z a + leviValue u z b) := by
    have hzγ := hsub hz
    have h0 (v : E) : 0 ≤ formValue (T z) v := by rw [hspec.2.2.1]; exact (huγ z hzγ).2 v
    have hh := planeLevi_upper (T z) a b h0 ha hb hab (hθB z)
    rw [hspec.2.2.1, hspec.2.2.1] at hh
    have hpos : 0 ≤ 8 * B * (leviValue u z a + leviValue u z b) :=
      mul_nonneg (mul_nonneg (by norm_num) hB)
        (add_nonneg ((huγ z hzγ).2 a) ((huγ z hzγ).2 b))
    have hu2 : u z ^ 2 ≤ 1 := by nlinarith [(huγ z hzγ).1.1, (huγ z hzγ).1.2]
    dsimp [Z]
    nlinarith [sq_nonneg (u z)]
  have hcomp := integral_mono_ae hZi.integrableOn hboundi (by
    filter_upwards [ae_restrict_mem hθc.measurableSet] with z hz
    exact hpoint z hz)
  have hzero (z : E) (hz : z ∉ tsupport θ) : Z z = 0 := by
    simp [Z, planeLevi_vanish a b hz]
  have heq : (∫ z in tsupport θ, Z z ∂μ) = ∫ z, Z z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  rw [heq, integral_const_mul, integral_add hia hib] at hcomp
  have hla := compact_levi_integral (μ := μ) hθc hγ hγc hγ0 hγF hK hγK hu
    (fun z hz => (huγ z hz).1) (fun z hz => (huγ z hz).2) a ha
  have hlb := compact_levi_integral (μ := μ) hθc hγ hγc hγ0 hγF hK hγK hu
    (fun z hz => (huγ z hz).1) (fun z hz => (huγ z hz).2) b hb
  refine ⟨hYi, ?_⟩
  change (∫ z, Y z ∂μ) ≤ C
  rw [hEq]
  dsimp [C]
  nlinarith

end KahlerExtension
