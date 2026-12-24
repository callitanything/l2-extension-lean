module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A minimum principle for nonnegative extended functions

To localize the submean condition in Lemma 5.2, apply a minimum
principle to the rotational average of a deficit on the unit disc.
The value at an interior pole may be infinite.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- The mean of `w` over the circle of radius |v| about `z` is at most `w z`, for all sufficiently
small complex numbers v. -/
def LocalSupermean (w : ℂ → ℝ≥0∞) (z : ℂ) : Prop :=
  ∀ᶠ v : ℂ in 𝓝 0, (∫⁻ a : Circle, w (z + (a : ℂ) * v) ∂circleLaw) ≤ w z

/-- Every nonempty open subset of the unit circle has positive measure. -/
theorem circleLaw_open_pos (U : Set Circle) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < circleLaw U := by
  unfold circleLaw
  exact hU.measure_pos _ hne

/-- If a lower semicontinuous function on the unit circle is at least `c` everywhere and has mean
at most `c`, then it equals `c` everywhere. -/
theorem eq_min_of_mean {f : Circle → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {c : ℝ≥0∞} (hc : ∀ a, c ≤ f a) (hm : (∫⁻ a, f a ∂circleLaw) ≤ c) :
    ∀ a, f a = c := by
  by_cases htop : c = ∞
  · intro a
    rw [htop]
    exact top_unique (htop ▸ hc a)
  · have hae : (fun _ : Circle => c) =ᵐ[circleLaw] f := by
      apply ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hc)
      · simp [lintegral_const, htop]
      · exact hf.measurable.aemeasurable
      · simpa [lintegral_const] using hm
    have hopen : IsOpen {a : Circle | c < f a} := hf.isOpen_preimage c
    have hnull : circleLaw {a : Circle | c < f a} = 0 := by
      have ht : ∀ᵐ a ∂circleLaw, ¬ c < f a := by
        filter_upwards [hae] with a ha
        simp [← ha]
      simpa only [ae_iff, not_not] using ht
    have hempty : {a : Circle | c < f a} = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro hn
      exact (ne_of_gt (circleLaw_open_pos _ hopen hn)) hnull
    intro a
    apply le_antisymm _ (hc a)
    by_contra h
    have : a ∈ {a : Circle | c < f a} := lt_of_not_ge h
    simp [hempty] at this

/-- Let `w ≥ 0` be a lower semicontinuous extended-real function on `ℂ` that satisfies
`LocalSupermean` at every point of the open unit disc. If `w ≥ c` on the unit circle, then
`w 0 ≥ c`. -/
theorem disc_minimum {w : ℂ → ℝ≥0∞} (hw : LowerSemicontinuous w)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → LocalSupermean w z)
    {c : ℝ≥0∞} (hb : ∀ z : ℂ, ‖z‖ = 1 → c ≤ w z) :
    c ≤ w 0 := by
  by_contra hnot
  have hlt : w 0 < c := lt_of_not_ge hnot
  let K : Set ℂ := closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : K.Nonempty := ⟨0, by simp [K]⟩
  obtain ⟨z, hzK, hzmin⟩ := (hw.lowerSemicontinuousOn K).exists_isMinOn hne hK
  let m := w z
  have hmle : m ≤ w 0 := hzmin (by simp [K])
  have hmc : m < c := lt_of_le_of_lt hmle hlt
  have hmin (y : ℂ) (hy : y ∈ K) : m ≤ w y := hzmin hy
  have hinterior (y : ℂ) (hy : y ∈ K) (hym : w y = m) : ‖y‖ < 1 := by
    have hy1 : ‖y‖ ≤ 1 := by simpa [K, mem_closedBall, dist_zero_right] using hy
    by_contra hn
    have he : ‖y‖ = 1 := le_antisymm hy1 (le_of_not_gt hn)
    have hh := hb y he
    rw [hym] at hh
    exact (not_le_of_gt hmc) hh
  have hlocal (y : ℂ) (hy : y ∈ K) (hym : w y = m) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ z, dist z y < δ → w z = m := by
    have hy1 := hinterior y hy hym
    have hnear : {v : ℂ | (∫⁻ a : Circle, w (y + (a : ℂ) * v) ∂circleLaw) ≤ w y} ∈ 𝓝 0 := hs y hy1
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hnear (ball_mem_nhds (0 : ℂ) (sub_pos.mpr hy1)))
    refine ⟨δ, hδ, ?_⟩
    intro z hzy
    let v := z - y
    have hv : v ∈ ball (0 : ℂ) δ := by simpa [v, mem_ball, dist_zero_right, dist_eq_norm] using hzy
    have hvm := (hδsub hv).1
    have hvr : ‖v‖ < 1 - ‖y‖ := by simpa [mem_ball, dist_zero_right] using (hδsub hv).2
    let f : Circle → ℝ≥0∞ := fun a => w (y + (a : ℂ) * v)
    have hf : LowerSemicontinuous f := hw.comp (by fun_prop)
    have hfmin : ∀ a, m ≤ f a := by
      intro a
      apply hmin
      have hh := norm_add_le y ((a : ℂ) * v)
      simp only [norm_mul, Circle.norm_coe, one_mul] at hh
      have hnorm : ‖y + (a : ℂ) * v‖ ≤ 1 := by linarith
      simpa [K, mem_closedBall, dist_zero_right] using hnorm
    have heq := eq_min_of_mean hf hfmin (by simpa [f, hym] using hvm)
    have h := heq 1
    simpa [f, v] using h
  let T : Set K := {y | w y ≤ m}
  have hTclosed : IsClosed T := (hw.isClosed_preimage m).preimage continuous_subtypeVal
  have hTopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyeq : w y = m := le_antisymm hy (hmin y y.property)
    obtain ⟨δ, hδ, hδsub⟩ := hlocal y y.property hyeq
    have hn : ((Subtype.val : K → ℂ) ⁻¹' ball y δ) ∈ 𝓝 y :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
    filter_upwards [hn] with t ht
    exact (hδsub t ht).le
  have hconn : IsConnected K := (convex_closedBall (0 : ℂ) 1).isConnected hne
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  have hzT : (⟨z, hzK⟩ : K) ∈ T := by change w z ≤ m; exact le_rfl
  have hall : (univ : Set K) ⊆ T := isPreconnected_univ.subset_isClopen ⟨hTclosed, hTopen⟩
    ⟨⟨z, hzK⟩, mem_univ _, hzT⟩
  have hboundary : (1 : ℂ) ∈ K := by simp [K]
  have hh : w 1 ≤ m := hall (mem_univ ⟨1, hboundary⟩)
  have hbc := hb 1 (by simp)
  exact (not_le_of_gt hmc) (hbc.trans hh)

end KahlerExtension
