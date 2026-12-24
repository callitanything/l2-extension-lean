module

public import KahlerExtension.Localization.ExtremalMass
public import KahlerExtension.Localization.Obstacle
public import KahlerExtension.Localization.UniformMA
public import KahlerExtension.Localization.LevelScale
public import KahlerExtension.Localization.LevelWindow

/-!
# Localization on compact positive levels

Proposition 4.1 for a fixed positive superlevel under two smooth
consequences of Lemma 2.2. The metric hypothesis is used only
through the smooth cutoffs on a fixed compact transition set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D S : Set E} {T : E → E →L[ℂ] E} {a b : E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : E} {r : ℝ} {q : E → ℝ} {t : ℝ}

/-- Let D be open with a C¹ closed form that has cutoffs as in Lemma 3.1(a), and let q be
continuous on the closed ball, C² with nonnegative Levi form inside, and less than t > 0 at
boundary points outside D. Given the two capacity properties of the ball in the orthonormal frame
a, b, every compact subset of the open ball that lies outside D and on which q ≥ 4t is
pluripolar. -/
theorem compact_level_polar
    (hdet : DetectsNonpolarCompacts μ a b p r) (hext : HasSmoothExtremals μ a b p r)
    (ha : ‖a‖ = 1) (hbn : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hD : IsOpen D) (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hcut : HasSmoothCutoffs D T) (hr : 0 < r) (ht : 0 < t)
    (hq : ContinuousOn q (closedBall p r))
    (hq2 : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z)
    (hl : ∀ z ∈ ball p r, ∀ v, 0 ≤ leviValue q z v)
    (hb : ∀ z ∈ sphere p r, z ∉ D → q z < t)
    (hS : IsCompact S) (hSr : S ⊆ ball p r) (hSq : ∀ z ∈ S, z ∉ D ∧ 4 * t ≤ q z) :
    IsPluripolar S := by
  by_contra hn
  obtain ⟨d, hd, hdet'⟩ := hdet S hS hSr hn
  obtain ⟨δ, hδ, hupper⟩ := exists_comparison_scale hq
  obtain ⟨θ, γ, F, hθ, hθc, hθr, hθ0, hone, hγ, hγc, hγr, hγ0, hγθ, hF, hFD,
    hθF⟩ := smooth_level_window hD hr hq hb
  obtain ⟨C, _, hbound⟩ := uniform_ma_decay (μ := μ) hD hT hc hθ hθc hθ0 hF hFD
    hγ hγc hγ0 hγθ ha hbn hab
  obtain ⟨χ, hχ, hplateau⟩ := hcut
  obtain ⟨ε, hε, he⟩ := eventually_below_mass (C := C) ht hδ hd
  obtain ⟨n, hn1, hn2⟩ := (he.and (hplateau F hF hFD)).exists
  let β := fun z => θ z * (1 - χ n z)
  have hβ : ContDiff ℝ 2 β := hθ.mul (contDiff_const.sub ((hχ n).1.of_le (by simp)))
  have hβ0 (z) : 0 ≤ β z := mul_nonneg (hθ0 z) (sub_nonneg.mpr ((hχ n).2.2.2.1 z).2)
  have hβγ : tsupport β ⊆ tsupport γ := by
    intro z hz
    have hzθ : z ∈ tsupport θ := tsupport_mul_subset_left hz
    exact subset_tsupport γ (by show γ z ≠ 0; rw [hγθ z hzθ]; norm_num)
  have hhigh (z) (hz : z ∈ closedBall p r) (hzD : z ∉ D) (hzq : t ≤ q z) :
      θ z = 1 ∧ β z = 1 := by
    have hc0 : χ n z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hzD ((hχ n).2.2.1 h))
    exact ⟨hone z hz hzD hzq, by simp [β, hone z hz hzD hzq, hc0]⟩
  obtain ⟨A, J, hA, hAr, hJ, hJA, hJS, hsafe, hAQ⟩ :=
    capacity_obstacle hD ht hq hθc hθr hγ.continuous hγc hγr hγθ hβ.continuous hhigh
  have hSJ : S ⊆ J :=
    fun z hz => hJS z (ball_subset_closedBall (hSr hz)) (hSq z hz).1 (hSq z hz).2
  obtain ⟨u, hu, hJu, hlower⟩ :=
    extremal_mass hext hdet' ht hδ hq2 hl hupper hA hAr hJ hJA hAQ hSJ
      (fun z hz => (hSq z hz).2) hβ hβ0 hγc hγr hβγ hε
  have htu : tsupport θ ∩ tsupport u ⊆ D :=
    fun z hz => (hsafe z hz.1 (fun hj => hJu z hj hz.2)).1
  have htuF : tsupport (fderiv ℝ θ) ∩ tsupport u ⊆ F := by
    intro z hz
    exact hθF ⟨hz.1, (hsafe z ((tsupport_fderiv_subset ℝ) hz.1) (fun hj => hJu z hj hz.2)).2⟩
  have hupp := hbound n _ (hχ n) hn2 u hu.1 htu hu.2 htuF
  dsimp only [β] at hlower
  linarith

end KahlerExtension
