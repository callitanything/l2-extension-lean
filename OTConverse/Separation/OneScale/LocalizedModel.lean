module

public import OTConverse.Separation.OneScale.GlobalModel
public import OTConverse.Separation.OneScale.BarrierLocalization
public import KahlerExtension.Foundations.MongeAmpere.RadialCut

/-!
# Localized smooth model at one scale

Cut the global model off near the unit sphere. The barrier localization estimates confine
possible negative Levi values to a prescribed neighborhood of the exceptional set.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- The barrier model can be cut off near the unit sphere while preserving a positive
Levi bound at the center and a nonnegative Levi form away from the barrier set. -/
theorem exists_localized_barrier_model (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : EuclideanSpace ℂ (Fin n) → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x, 0 ≤ b x) ∧ 1 ≤ b 0 ∧ (∀ x, 3 / 2 ≤ ‖x‖ → b x = 0) ∧
      (∀ x, ‖x‖ ≤ barrierAlpha n / 16 → ∀ v, ‖v‖ ^ 2 ≤ leviValue b x v) ∧
      (∀ x, (∀ y ∈ barrierSet (barrierCoeff n) (barrierAlpha n), ε ≤ dist x y) →
        ∀ v, 0 ≤ leviValue b x v) := by
  let E := EuclideanSpace ℂ (Fin n)
  let X : Set E := barrierSet (barrierCoeff n) (barrierAlpha n)
  obtain ⟨δ, hδ, hδq, hδa, hloc⟩ := barrier_annulus_localization n hε
  obtain ⟨g, hg, hg0, hglev, hgcenter, hgouter⟩ := exists_barrier_global_model n hδ hδa
  have ha : 0 < 1 - δ / 2 := by linarith
  have har : 1 - δ / 2 < 1 + δ / 2 := by linarith
  obtain ⟨θ, hθ, _, hθsupp, hθbounds, hθone, _⟩ := radial_cutoff (0 : E) ha har
  let b : E → ℝ := fun x => θ x * g x
  have hbs : ContDiff ℝ ∞ b := hθ.mul hg
  have hinner (x : E) (hx : ‖x‖ < 1 - δ / 2) : θ x = 1 := by
    have hx' : x ∈ closedBall (0 : E) (1 - δ / 2) := by
      simpa [mem_closedBall, dist_zero_right] using hx.le
    exact hθone hx'
  have houter (x : E) (hx : 1 + δ / 2 ≤ ‖x‖) : θ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hsupp
    have hh := hθsupp hsupp
    have hh' : ‖x‖ < 1 + δ / 2 := by simpa [mem_ball, dist_zero_right] using hh
    linarith
  have hzero_good (x : E) (hxnorm : |‖x‖ - 1| ≤ δ) (hxlarge : 1 / 2 ≤ ‖x‖)
      (hxgood : x ∉ thickening (ε / 2) X) : g x = 0 := by
    apply hgouter x hxlarge
    intro i
    by_contra hn
    have hlt : |(barrierSigma (barrierCoeff n) (barrierAlpha n) i x).re| ≤ δ :=
      (le_of_lt (lt_of_not_ge hn))
    exact hxgood (hloc x hxnorm ⟨i, hlt⟩)
  have hradius : barrierAlpha n / 8 < 1 - δ / 2 := by
    have ha := barrierAlpha_bounds n
    nlinarith [ha.1, ha.2.2]
  have hcenter_event (x : E) (hx : ‖x‖ ≤ barrierAlpha n / 16) :
      b =ᶠ[𝓝 x] fun z : E => 1 + ‖z‖ ^ 2 := by
    have hxball : x ∈ ball (0 : E) (barrierAlpha n / 8) := by
      have ha := (barrierAlpha_bounds n).1
      simpa [mem_ball, dist_zero_right] using (show ‖x‖ < barrierAlpha n / 8 by linarith)
    filter_upwards [isOpen_ball.mem_nhds hxball] with z hz
    have hz' : ‖z‖ < barrierAlpha n / 8 := by simpa [mem_ball, dist_zero_right] using hz
    rw [show b z = θ z * g z by rfl, hinner z (lt_trans hz' hradius), hgcenter z hz'.le, one_mul]
  have hcenter_lev (x v : E) (hx : ‖x‖ ≤ barrierAlpha n / 16) : leviValue b x v = ‖v‖ ^ 2 := by
    rw [leviValue_congr_nhds (hcenter_event x hx)]
    have hn : ContDiff ℝ 2 (fun z : E => ‖z‖ ^ 2) := contDiff_id.norm_sq ℂ
    have h := leviValue_add (p := x)
      (contDiff_const : ContDiff ℝ 2 (fun _ : E => (1 : ℝ))).contDiffAt hn.contDiffAt v
    rw [h, leviValue_const, zero_add]
    simpa using leviValue_norm_sub_sq (0 : E) x v
  have haway (x : E) (hx : ∀ y ∈ X, ε ≤ dist x y) (v : E) : 0 ≤ leviValue b x v := by
    have hxnot : x ∉ thickening ε X := by
      intro hh
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hh
      linarith [hx y hy]
    have hclosure : closure (thickening (ε / 2) X) ⊆ thickening ε X :=
      (closure_thickening_subset_cthickening _ _).trans
        (cthickening_subset_thickening' hε (by linarith) _)
    have hxnotcl : x ∉ closure (thickening (ε / 2) X) := fun h => hxnot (hclosure h)
    by_cases hxin : ‖x‖ < 1 - δ / 2
    · have hxball : x ∈ ball (0 : E) (1 - δ / 2) := by simpa [mem_ball, dist_zero_right]
      have he : b =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_ball.mem_nhds hxball] with z hz
        have hz' : ‖z‖ < 1 - δ / 2 := by simpa [mem_ball, dist_zero_right] using hz
        simp [b, hinner z hz']
      rw [leviValue_congr_nhds he]
      exact hglev x v
    · by_cases hxout : 1 + δ / 2 < ‖x‖
      · have hopen : IsOpen {z : E | 1 + δ / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have he : b =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hxout] with z hz
          simp [b, houter z hz.le]
        rw [leviValue_congr_nhds he, leviValue_const]
      · have hxmin : 1 - δ / 2 ≤ ‖x‖ := le_of_not_gt hxin
        have hxmax : ‖x‖ ≤ 1 + δ / 2 := le_of_not_gt hxout
        let A : Set E := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1 + δ} ∩
          (closure (thickening (ε / 2) X))ᶜ
        have hA : IsOpen A := ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).inter isClosed_closure.isOpen_compl
        have hxA : x ∈ A := by
          constructor
          · constructor <;> linarith
          · exact hxnotcl
        have he : b =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hA.mem_nhds hxA] with z hz
          have hzn : |‖z‖ - 1| ≤ δ := by
            apply abs_le.mpr
            constructor <;> linarith [hz.1.1, hz.1.2]
          have hzlarge : 1 / 2 ≤ ‖z‖ := by linarith [hz.1.1]
          have hzgood : z ∉ thickening (ε / 2) X := fun h => hz.2 (subset_closure h)
          simp [b, hzero_good z hzn hzlarge hzgood]
        rw [leviValue_congr_nhds he, leviValue_const]
  refine ⟨b, hbs, ?_, ?_, ?_, ?_, haway⟩
  · intro x
    exact mul_nonneg (hθbounds x).1 (hg0 x)
  · have h0 : ‖(0 : E)‖ ≤ barrierAlpha n / 16 := by
      have := (barrierAlpha_bounds n).1
      simpa using (show 0 ≤ barrierAlpha n / 16 by positivity)
    have he := (hcenter_event 0 h0).eq_of_nhds
    simpa using he.ge
  · intro x hx
    change θ x * g x = 0
    rw [houter x (by linarith), zero_mul]
  · intro x hx v
    rw [hcenter_lev x v hx]

end OTConverse
