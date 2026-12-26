module

public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.AffineSection.Volume
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almost-everywhere finiteness on a connected open set

For a local pole function, being finite at one point is enough to apply the approximation
argument almost everywhere. The proof propagates local almost-everywhere finiteness through
the connected open set.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

/-- A plurisubharmonic function that is finite at one point of a connected open planar set is
finite almost everywhere on that set. -/
theorem psh_ae_ne_bot_on {U : Set ℂ} {ψ : ℂ → EReal}
    (hU : IsOpen U) (hc : IsConnected U) (hψ : IsPSHOn ψ U)
    (hf : ∃ y ∈ U, ψ y ≠ ⊥) :
    ∀ᵐ z ∂complexVolume ℂ, z ∈ U → ψ z ≠ ⊥ := by
  let μ := complexVolume ℂ
  let A : Set ℂ := {x | ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
    ∀ᵐ z ∂μ, z ∈ V → ψ z ≠ ⊥}
  have hAopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V, hV, hxV, hVU, hVfin⟩ := hx
    exact mem_of_superset (hV.mem_nhds hxV) (fun z hz => ⟨V, hV, hz, hVU, hVfin⟩)
  have hexball (x : ℂ) (hx : x ∈ U) : ∃ r : ℝ, 0 < r ∧ closedBall x (4 * r) ⊆ U := by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨r / 8, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hrU
  have hball (x : ℂ) (r : ℝ) (hr : 0 < r) (hrU : closedBall x (4 * r) ⊆ U)
      (y : ℂ) (hy : y ∈ ball x r) (hyfin : ψ y ≠ ⊥) :
      ∀ᵐ z ∂μ, z ∈ ball x (2 * r) → ψ z ≠ ⊥ := by
    obtain ⟨M, _, hM⟩ := hψ.compact_bound (isCompact_closedBall x (4 * r)) hrU
    have hbig : IsPSHOn ψ (ball x (4 * r)) := hψ.mono (ball_subset_closedBall.trans hrU)
    have hs : IsPSHOn ψ (ball x (2 * r)) := hψ.mono
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrU)
    have hfin := hbig.lintegral_deficit_lt_top (μ := μ)
      (fun z hz => hM z (ball_subset_closedBall hz)) hy hyfin
    have hae := ae_lt_top (hs.measurable_localDeficit isOpen_ball M) (ne_of_lt hfin)
    filter_upwards [hae] with z hz hzball
    intro hbot
    have htop : localDeficit (ball x (2 * r)) M ψ z = ∞ := by
      simp [localDeficit, hzball, deficit, hbot]
    rw [htop] at hz
    exact lt_irrefl _ hz
  have hAclosed : closure A ∩ U ⊆ A := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := hexball x hx.2
    have hinter : (ball x r ∩ A).Nonempty :=
      mem_closure_iff_nhds.mp hx.1 (ball x r) (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨w, hwball, hwA⟩ := hinter
    obtain ⟨V, hV, hwV, hVU, hVfin⟩ := hwA
    have hopen : IsOpen (V ∩ ball x r) := hV.inter isOpen_ball
    have hne : (V ∩ ball x r).Nonempty := ⟨w, hwV, hwball⟩
    have hμne : μ (V ∩ ball x r) ≠ 0 := hopen.measure_ne_zero μ hne
    have hae : ∀ᵐ z ∂μ.restrict (V ∩ ball x r), ψ z ≠ ⊥ := by
      filter_upwards [ae_restrict_of_ae hVfin, ae_restrict_mem hopen.measurableSet] with z hz hzmem
      exact hz hzmem.1
    obtain ⟨y, ⟨hyV, hyball⟩, hyfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμne hae
    refine ⟨ball x (2 * r), isOpen_ball, mem_ball_self (by positivity), ?_, hball x r hr hrU y hyball hyfin⟩
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrU
  have hAne : (U ∩ A).Nonempty := by
    obtain ⟨y, hyU, hyfin⟩ := hf
    obtain ⟨r, hr, hrU⟩ := hexball y hyU
    refine ⟨y, hyU, ball y (2 * r), isOpen_ball, mem_ball_self (by positivity), ?_,
      hball y r hr hrU y (mem_ball_self hr) hyfin⟩
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrU
  have hUA : U ⊆ A := hc.isPreconnected.subset_of_closure_inter_subset hAopen hAne hAclosed
  choose V hVo hxV hVU hVfin using fun x : U => hUA x.property
  have hcover : U ⊆ ⋃ x : U, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨I, hIc, hI⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hVo hcover
  have hIne : I.Nonempty := by
    obtain ⟨z, hzU⟩ := hc.nonempty
    have hzcover := hI hzU
    simp only [mem_iUnion] at hzcover
    obtain ⟨i, hi, _⟩ := hzcover
    exact ⟨i, hi⟩
  obtain ⟨s, hs⟩ := hIc.exists_eq_range hIne
  have hae : ∀ᵐ z ∂μ, ∀ n : ℕ, z ∈ V (s n) → ψ z ≠ ⊥ :=
    ae_all_iff.mpr (fun n => hVfin (s n))
  filter_upwards [hae] with z hz hzU
  have hzcover := hI hzU
  simp only [mem_iUnion] at hzcover
  obtain ⟨i, hi, hzV⟩ := hzcover
  rw [hs] at hi
  obtain ⟨n, rfl⟩ := hi
  exact hz n hzV

end OTConverse
