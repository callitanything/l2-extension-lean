module

public import KahlerExtension.Cutoffs.PolarDefect.Decay
public import KahlerExtension.Foundations.MongeAmpere.Detection
public import KahlerExtension.Foundations.Pluripolar.PolarCover
public import KahlerExtension.Cutoffs.SmoothRemoval
public import KahlerExtension.Foundations.Current.CoeffTrace

/-!
# Pluripolarity of the defect

Lemma 3.3 in every dimension. The defect of a closed zero extension with
cutoffs of small gradient is pluripolar, so the set removed in
Theorem 1.2(a) is pluripolar.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D G : Set E}
  {A : E → E →L[ℂ] E} {p : E} {r : ℝ}

/-- The local statement on a small closed ball around a point of the defect. -/
theorem defect_core [Nontrivial E] (hD : IsOpen D) (hcut : HasSmoothCutoffs D A) (hr : 0 < r)
    (hz : μ (closedBall p r \ D) = 0) (hmass : HasBoundedCofactorMass μ D A p r) :
    IsPluripolar (closedBall p (r / 8) \ D) := by
  by_contra hn
  let b := stdOrthonormalBasis ℂ E
  let K := closedBall p (r / 8) \ D
  have hK : IsCompact K := (isCompact_closedBall p (r / 8)).diff hD
  have hKb : K ⊆ ball p (2 * r) := fun z hz =>
    (closedBall_subset_ball (by linarith : r / 8 < 2 * r)) hz.1
  obtain ⟨d, hd, hdetect⟩ := detectsFullCompacts μ b p (2 * r) K hK hKb hn
  obtain ⟨θ, h1, h2, h3, h4, h5, -⟩ :=
    radial_cutoff p (show 0 < r / 4 by positivity) (show r / 4 < r / 2 by linarith)
  have hθ : IsBallTest p (r / 2) θ :=
    ⟨h1, h2, h3.trans ball_subset_closedBall, fun z => (h4 z).1⟩
  obtain ⟨η, hη, hplateau⟩ := hcut
  have hl (x : E) (hx : x ∈ D) : ∀ᶠ n in atTop, η n x = 1 := by
    filter_upwards [hplateau {x} isCompact_singleton (singleton_subset_iff.mpr hx)] with n hn
    exact hn x (mem_singleton x)
  obtain ⟨n, hn⟩ := (frameMA_decay hD hr hz hmass hη hl _ b b.orthonormal (r / 2)
    (by linarith) θ hθ d hd).exists
  let V := ball p (r / 4) \ tsupport (η n)
  have hV : IsOpen V := isOpen_ball.sdiff (isClosed_tsupport _)
  have hKV : K ⊆ V := fun z hz =>
    ⟨(closedBall_subset_ball (by linarith : r / 8 < r / 4)) hz.1,
      fun hmem => hz.2 ((hη n).2.2.1 hmem)⟩
  have hVs : V ⊆ ball p r := fun z hz => ball_subset_ball (by linarith : r / 4 ≤ r) hz.1
  obtain ⟨u, hu, hlow⟩ := hdetect r hr (by linarith) V hV hKV hVs
  have hless := hn u hu
  have hVc : V ⊆ closedBall p r := hVs.trans ball_subset_closedBall
  have hcont : Continuous (fun z => θ z * (1 - η n z)) :=
    h1.continuous.mul (continuous_const.sub (hη n).1.continuous)
  have hle : ∫ z in V, frameMA b u z ∂μ ≤ ∫ z, θ z * (1 - η n z) * frameMA b u z ∂μ := by
    rw [← integral_indicator hV.measurableSet]
    apply integral_mono
    · exact (integrable_indicator_iff hV.measurableSet).mpr
        (frameMA_integrableOn hu.1 (isCompact_closedBall p r) hVc)
    · exact weight_integrable hcont h2.mul_right (subset_univ _)
        (frameMA_continuous hu.1 b).continuousOn
    · intro z
      by_cases hz : z ∈ V
      · have e1 : θ z = 1 := h5 (ball_subset_closedBall hz.1)
        have e2 : η n z = 0 := image_eq_zero_of_notMem_tsupport hz.2
        simp [indicator_of_mem hz, e1, e2]
      · simp only [indicator_of_notMem hz]
        by_cases hzr : z ∈ closedBall p r
        · exact mul_nonneg (mul_nonneg (h4 z).1 (by linarith [((hη n).2.2.2.1 z).2]))
            (hu.frameMA_nonneg b hzr)
        · have : z ∉ tsupport θ := fun h =>
            hzr ((closedBall_subset_closedBall (by linarith : r / 2 ≤ r)) (hθ.2.2.1 h))
          simp [image_eq_zero_of_notMem_tsupport this]
  linarith

/-- Lemma 3.3: the defect of the closed zero extension is pluripolar. -/
theorem IsClosedZeroExtension.isPluripolar_sdiff
    (h : IsClosedZeroExtension μ D G A) (hD : IsOpen D) (hGD : G ⊆ closure D)
    (hA : ContDiffOn ℝ ∞ A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hcut : HasSmoothCutoffs D A) : IsPluripolar (G \ D) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hempty : G \ D = ∅ := by
      refine sdiff_eq_empty.mpr fun z hz => ?_
      obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨z, hGD hz⟩
      rwa [Subsingleton.elim z y]
    rw [hempty]
    exact ⟨fun _ => 0, isPSHOn_const (0 : EReal) (by simp) univ, ⟨0, by simp⟩, by simp⟩
  apply isPluripolar_of_open_cover
  intro x hx
  have hAc : ContinuousOn A D := hA.continuousOn
  obtain ⟨V₁, hV₁, hx₁, hi₁⟩ := h.1 x hx.1
  obtain ⟨V₂, hV₂, hx₂, hc₂⟩ := h.2 x hx.1
  obtain ⟨V₃, hV₃, hx₃, -, hnull, -⟩ :=
    (hcut.local_removal hD hAc hp (h.1.trace (stdOrthonormalBasis ℂ E))) x ⟨hx.1, hGD hx.1⟩
      univ univ_mem
  let U := V₁ ∩ V₂
  have hU : IsOpen U := hV₁.inter hV₂
  have hi (v w : E) : IntegrableOn (fun z => realTwoForm (A z) v w) (U ∩ D) μ :=
    (hi₁ v w).mono_set (inter_subset_inter_left D inter_subset_left)
  have hc : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ v w t, exteriorTest μ D A f v w t = 0 :=
    fun f hf hfc hfs => hc₂ f hf hfc (hfs.trans inter_subset_right)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.inter hV₃) x ⟨⟨hx₁, hx₂⟩, hx₃⟩
  have hsub (t : ℝ) (ht : t < ε) : closedBall x t ⊆ U ∩ V₃ :=
    (closedBall_subset_ball ht).trans hεU
  have hr : 0 < ε / 4 := by positivity
  have hz : μ (closedBall x (ε / 4) \ D) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left
      ((hsub _ (by linarith)).trans inter_subset_right)) hnull
  have hmass : HasBoundedCofactorMass μ D A x (ε / 4) :=
    zero_extension_mass hi hc hU hD hAc hp hr (show ε / 4 < ε / 2 by linarith)
      ((hsub _ (by linarith)).trans inter_subset_left)
  have hpolar := defect_core hD hcut hr hz hmass
  refine ⟨ball x (ε / 4 / 8), isOpen_ball, mem_ball_self (by positivity), hpolar.mono ?_⟩
  exact fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.2⟩

end KahlerExtension
