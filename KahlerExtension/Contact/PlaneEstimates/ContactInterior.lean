module

public import KahlerExtension.Contact.PlaneEstimates.Polar
public import KahlerExtension.Foundations.AffineSection.Integral
public import KahlerExtension.Foundations.Pluripolar.NullPole

/-!
# Location of the center after plane localization

In Lemma 5.6 we start with an unrestricted contact ball.
Use the conclusion (5.1) of Lemma 5.4 for the full complement of
the original domain in one admissible direction to obtain density
on a neighborhood of the center.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D S U : Set E} {p : E} {r : ℝ} {q : E → ℝ}

/-- Let a contact ball with function q be given. If the part of the ball outside `S` where q > 0
is pluripolar on almost every translate of the admissible two-planes, then the center lies in the
interior of the closure of `S`. The set `D` of the contact ball and the set `S` are unrelated in
the statement. -/
theorem IsContactBall.interior_of_polar (h : IsContactBall U D p r q)
    (hp : HasPolarContactSections S p r q) : p ∈ interior (closure S) := by
  obtain ⟨c, hc, W, hW, ⟨a, ha⟩, hplanes⟩ := h.2.2.2.2.2.2.2
  obtain ⟨P, hP, _, _, hlev⟩ := hplanes a ha
  have hpol := hp P hP ⟨c, hc, hlev⟩
  have hqp : ContinuousAt q p := (h.2.2.2.2.1 p (mem_closedBall_self h.2.2.1.le)).self_of_nhds.continuousAt
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ ball p r ∧ 0 < q z :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self h.2.2.1)) (hqp (Ioi_mem_nhds h.2.2.2.2.2.1))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hδ))
  intro z hz
  by_contra hzc
  let V := ball p δ ∩ (closure S)ᶜ
  have hV : IsOpen V := isOpen_ball.inter isClosed_closure.isOpen_compl
  have hzV : z ∈ V := ⟨hz, hzc⟩
  obtain ⟨e, he, hesub⟩ := Metric.isOpen_iff.mp hV z hzV
  let K := closedBall z (e / 2)
  have hK : IsCompact K := isCompact_closedBall z (e / 2)
  have hKV : K ⊆ V := (closedBall_subset_ball (by linarith : e / 2 < e)).trans hesub
  have hKpos : 0 < (complexVolume E) K := by
    have hb := measure_ball_pos (complexVolume E) z (show 0 < e / 2 by positivity)
    exact lt_of_lt_of_le hb (measure_mono ball_subset_closedBall)
  have hKfinite : (complexVolume E) K ≠ ⊤ := hK.measure_ne_top
  have hsec : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' K) = 0 := by
    filter_upwards [hpol] with y hy
    have hsub : sectionMap y.val P.subtypeₗᵢ ⁻¹' K ⊆
        {z | sectionMap y.val P.subtypeₗᵢ z ∈ ball p r ∧
          sectionMap y.val P.subtypeₗᵢ z ∉ S ∧ 0 < q (sectionMap y.val P.subtypeₗᵢ z)} := by
      intro w hw
      have hwV := hKV hw
      have hwq := hδsub hwV.1
      exact ⟨hwq.1, fun hs => hwV.2 (subset_closure hs), hwq.2⟩
    have hnull := (hy.mono hsub).null (complexVolume ↥P)
    simp [Measure.real, hnull]
  have hh := (volume_family P hK).2
  have hzero : (∫ y : Pᗮ, (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' K)
      ∂complexVolume ↥(Pᗮ)) = 0 := integral_eq_zero_of_ae hsec
  rw [hzero] at hh
  have hreal : 0 < (complexVolume E).real K := ENNReal.toReal_pos hKpos.ne' hKfinite
  linarith

end KahlerExtension
