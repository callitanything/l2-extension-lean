module

public import KahlerExtension.Contact.Configuration.MaxPoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A local defining function at the contact point

The function of Lemma 5.6 is used where its logarithm has
nonzero argument. The upper bound is valid on the entire complement
in a neighborhood of the point.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : Set E} {x w p : E} {g : ℂ → ℂ} {ε : ℝ} {τ : ℂ} {L : E →L[ℂ] ℂ}

/-- The function z ↦ -log ‖z - (x + s w)‖ - Re g(s) + ε |s|² - M with s = τ + L(z - p). The affine
parameter s equals τ at the point of contact `p`. -/
def contactSigma (x w p : E) (g : ℂ → ℂ) (ε M : ℝ) (τ : ℂ)
    (L : E →L[ℂ] ℂ) (z : E) : ℝ :=
  let s := τ + L (z - p)
  (-Real.log ‖z - (x + s • w)‖) - (g s).re + ε * ‖s‖ ^ 2 - M

/-- If `p` realizes the distance from x + τ w to the complement of `G`, and M is the value of
`contactDefect` at τ, then `contactSigma` vanishes at `p`. -/
theorem contactSigma_zero (hd : ‖p - (x + τ • w)‖ = infDist (x + τ • w) Gᶜ) :
    contactSigma x w p g ε (contactDefect G x w g ε τ) τ L p = 0 := by
  simp only [contactSigma, contactDefect, sub_self, map_zero, add_zero,
    hd, logBarrier]

/-- If g is entire and p ≠ x + τ w, then `contactSigma` is smooth at every point near `p`, for all
values of ε, M and L. -/
theorem contactSigma_smooth (hg : Differentiable ℂ g) (hp : p - (x + τ • w) ≠ 0)
    (ε M : ℝ) (L : E →L[ℂ] ℂ) :
    ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (contactSigma x w p g ε M τ L) z := by
  let s : E → ℂ := fun z => τ + L (z - p)
  let q : E → E := fun z => z - (x + s z • w)
  have hs : ContDiff ℝ ∞ s := by
    dsimp [s]
    exact contDiff_const.add ((L.restrictScalars ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const))
  let T : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hq : ContDiff ℝ ∞ q := by
    dsimp [q]
    exact contDiff_id.sub (contDiff_const.add ((T.restrictScalars ℝ).contDiff.comp hs))
  have hpq : q p ≠ 0 := by simpa [q, s] using hp
  have hnear : ∀ᶠ z in 𝓝 p, q z ≠ 0 :=
    hq.continuous.continuousAt.eventually_ne hpq
  filter_upwards [hnear] with z hz
  have hn : ContDiffAt ℝ ∞ (fun z => ‖q z‖) z := hq.contDiffAt.norm ℂ hz
  have hgc : ContDiffAt ℂ ∞ g (s z) := (hg.analyticAt (s z)).contDiffAt
  have hg' : ContDiffAt ℝ ∞ g (s z) := hgc.restrict_scalars ℝ
  have hgs : ContDiffAt ℝ ∞ (fun z => (g (s z)).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z (hg'.comp z hs.contDiffAt)
  have hlogs : ContDiffAt ℝ ∞ (fun z => Real.log ‖q z‖) z := hn.log (norm_ne_zero_iff.mpr hz)
  change ContDiffAt ℝ ∞ (fun z => -Real.log ‖q z‖ - (g (s z)).re + ε * ‖s z‖ ^ 2 - M) z
  exact ((hlogs.neg.sub hgs).add (contDiffAt_const.mul (hs.contDiffAt.norm_sq ℂ))).sub contDiffAt_const

/-- Let the closed disc z ↦ x + z w lie in the open set `G`, and let `contactDefect` attain its
maximum over the closed unit disc at τ with |τ| < 1. With M equal to this maximum, `contactSigma`
is at most 0 at the points outside `G` near `p`, for every point `p` and every linear form L. -/
theorem contactSigma_nonpos (hG : IsOpen G) (hne : Gᶜ.Nonempty) (ht : ‖τ‖ < 1)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G)
    (hm : ∀ z : ℂ, ‖z‖ ≤ 1 → contactDefect G x w g ε z ≤ contactDefect G x w g ε τ)
    (p : E) (L : E →L[ℂ] ℂ) :
    ∀ᶠ z in 𝓝 p, z ∉ G →
      contactSigma x w p g ε (contactDefect G x w g ε τ) τ L z ≤ 0 := by
  let s : E → ℂ := fun z => τ + L (z - p)
  have hs : Continuous s := by
    dsimp [s]
    exact continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
  have hsp : s p = τ := by simp [s]
  have hnear : ∀ᶠ z in 𝓝 p, ‖s z‖ < 1 := by
    have ht' : s p ∈ ball (0 : ℂ) 1 := by simpa [hsp, mem_ball, dist_zero_right] using ht
    have hh := hs.continuousAt (isOpen_ball.mem_nhds ht')
    filter_upwards [hh] with z hz
    simpa [mem_ball, dist_zero_right] using hz
  filter_upwards [hnear] with z hz hzG
  have hzD : x + s z • w ∈ G := hd (s z) hz.le
  have hdpos : 0 < infDist (x + s z • w) Gᶜ :=
    (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hzD)
  have hdle : infDist (x + s z • w) Gᶜ ≤ ‖z - (x + s z • w)‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using infDist_le_dist_of_mem (show z ∈ Gᶜ from hzG)
  have hlog := Real.log_le_log hdpos hdle
  have hmax := hm (s z) hz.le
  change -Real.log ‖z - (x + s z • w)‖ - (g (s z)).re + ε * ‖s z‖ ^ 2 -
    contactDefect G x w g ε τ ≤ 0
  change -Real.log (infDist (x + s z • w) Gᶜ) - (g (s z)).re + ε * ‖s z‖ ^ 2 ≤
    contactDefect G x w g ε τ at hmax
  linarith

end KahlerExtension
