module

public import KahlerExtension.Extension.SectionTrace.AnchorTrace
public import KahlerExtension.Extension.SectionTrace.ShiftSection
public import KahlerExtension.Cutoffs.CutoffLemma
public import KahlerExtension.Cutoffs.Smooth.SectionCutoffs

/-!
# Nullity on a ball in the prescribed section

At a center in the original set, the trace bound in Lemma 7.1
allows the direct application of Lemma 3.1 on the translated ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

/-- Let the form be continuous and nonnegative on the open set `D`, with coefficients integrable
on `U ∩ D` and with the extension by zero closed on the open set `U`, and let `D` have smooth
cutoffs. If the closed balls about x of radius 6 R and 3 r lie in `U` and in `D`, where 0 < r ≤ R,
then on every linear section through x the part of the ball of radius R outside `D` is a null set
for the measure of the section. -/
theorem anchor_null
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (hcut : HasSmoothCutoffs D A) :
    ν (ball (0 : S) R \ (sectionMap x L ⁻¹' D)) = 0 := by
  let b := stdOrthonormalBasis ℂ S
  have hR : 0 < R := hr.trans_le hrR
  have htrace := anchor_trace hD hU hA hp hi h hr hrR hx hxD ν L b
  have hmass := shift_section_mass ν hD x L b (s := (0 : S)) (y := (0 : S))
    (by simpa using hR) (by simpa [sectionMap] using htrace)
  have hopen : IsOpen (sectionMap x L ⁻¹' D) :=
    hD.preimage (sectionMap_isometry x L).continuous
  have hcont := sectionForm_continuousOn hA x L
  have hpos : ∀ z ∈ sectionMap x L ⁻¹' D, ∀ v, 0 ≤ formValue (sectionForm x L A z) v := by
    intro z hz v
    rw [sectionForm_apply]
    exact hp _ hz _
  have hne : (ball (0 : S) R ∩ (sectionMap x L ⁻¹' D)).Nonempty := by
    refine ⟨0, mem_ball_self hR, ?_⟩
    apply hxD
    simpa [sectionMap] using (show 0 ≤ 3 * r by positivity)
  exact ((hcut.section x L).removal (μ := ν) hopen hcont hpos b isOpen_ball
    (convex_ball (0 : S) R) hne hmass).1

end KahlerExtension
