module

public import KahlerExtension.Foundations.Plane.FixedLevi
public import KahlerExtension.Foundations.Plane.Stokes

/-!
# A fixed majorant for the cutoff energy

In Lemma 6.1(b), the mass of the second derivative test is bounded
independently of the cutoff. The compact set may depend on the
fixed outer function.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E}
  {T : E → E →L[ℂ] E} {N : Set E} {ζ ξ : E → ℝ}

/-- Let the form be closed and continuously differentiable on the open set `D`, with coefficients
integrable on `N` ∩ `D`. Let ζ have values in [0, 1] on the open set `N`, with the part of its
support in `N` contained in `D`, and let ξ have compact support in `N`. The integral over `N` ∩ `D`
of ξ times the density `planeLevi` of ζ² is at most the integral of the absolute value of the
density of ξ. The bound does not depend on ζ. -/
theorem plane_square_test (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T) (hN : IsOpen N)
    (hi : ∀ v w : E, IntegrableOn (fun z => realTwoForm (T z) v w) (N ∩ D) μ)
    (hξ : ContDiff ℝ 2 ξ) (hxc : HasCompactSupport ξ)
    (hxs : tsupport ξ ⊆ N)
    (hζ : ContDiff ℝ 2 ζ) (hζs : N ∩ tsupport ζ ⊆ D)
    (hζb : ∀ z ∈ N, ζ z ∈ Icc (0 : ℝ) 1)
    (a b : E) :
    let H := fun z => ξ z * planeLevi (T z) a b (fun x => ζ x ^ 2) z
    IntegrableOn H (N ∩ D) μ ∧
      (∫ z in N ∩ D, H z ∂μ) ≤ ∫ z in N ∩ D, |planeLevi (T z) a b ξ z| ∂μ := by
  have hzs : tsupport (fun x => ζ x ^ 2) ⊆ tsupport ζ := by
    simpa only [pow_two] using (tsupport_mul_subset_left :
      tsupport (fun x => ζ x * ζ x) ⊆ tsupport ζ)
  have hk : IsCompact (tsupport ξ ∩ tsupport (fun x => ζ x ^ 2)) :=
    hxc.inter_right (isClosed_tsupport _)
  have hs : tsupport ξ ∩ tsupport (fun x => ζ x ^ 2) ⊆ N ∩ D := by
    intro x hx
    have hn : x ∈ N := hxs hx.1
    exact ⟨hn, hζs ⟨hn, hzs hx.2⟩⟩
  have hclosed : IsClassicallyClosed (N ∩ D) T := by
    intro x hx
    exact hc x hx.2
  have hst := plane_stokes (μ := μ) (hN.inter hD) (hT.mono inter_subset_right)
    hclosed hξ (hζ.pow 2) hk hs a b
  have hfix : IntegrableOn (fun z => planeLevi (T z) a b ξ z) (N ∩ D) μ := by
    exact (planeLevi_integrable (D := D) hξ hxc hxs hi a b).mono_set inter_subset_right
  dsimp only at hst ⊢
  refine ⟨hst.1, ?_⟩
  rw [hst.2.2]
  apply integral_mono_ae hst.2.1 hfix.abs
  filter_upwards [ae_restrict_mem (hN.inter hD).measurableSet] with z hz
  have hzbound := hζb z hz.1
  have hsq : ζ z ^ 2 ≤ 1 := by nlinarith [hzbound.1, hzbound.2, sq_nonneg (ζ z - 1)]
  calc
    ζ z ^ 2 * planeLevi (T z) a b ξ z ≤
        ζ z ^ 2 * |planeLevi (T z) a b ξ z| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    _ ≤ 1 * |planeLevi (T z) a b ξ z| :=
      mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    _ = _ := one_mul _

end KahlerExtension
