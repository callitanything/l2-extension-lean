module

public import KahlerExtension.Contact.Configuration.LeviProfile
public import KahlerExtension.Contact.Configuration.LineSlope
public import KahlerExtension.Foundations.Levi.LeviSquare

/-!
# Strict positivity on a single complex line

The two contributions in Lemma 5.6 cannot vanish together.
A line along which the affine parameter is constant has nonzero
transverse derivative.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

/-- Let u be C² at 0 with u(0) = 0 and u(z) = Re h(z) + ε |τ + z a|² near 0, where h is analytic
at 0 and ε > 0. Suppose that h'(0) = -b if a = 0, and that (a, b) ≠ 0. Then u + u² has positive
Levi form at 0 in the direction 1. -/
theorem strict_profile {u : ℂ → ℝ} {h : ℂ → ℂ} {ε : ℝ} {τ a b : ℂ}
    (hu : ContDiffAt ℝ 2 u 0) (hz : u 0 = 0)
    (ha : AnalyticAt ℂ h 0) (hd : a = 0 → HasDerivAt h (-b) 0)
    (he : u =ᶠ[𝓝 0] (fun z => (h z).re + ε * ‖τ + z * a‖ ^ 2))
    (hε : 0 < ε) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < leviValue (fun z => u z + u z ^ 2) 0 1 := by
  rw [leviValue_add hu (hu.pow 2), leviValue_square_zero hu hz, leviValue_profile ha he]
  simp only [smul_eq_mul, mul_one]
  by_cases haz : a = 0
  · have hb : b ≠ 0 := hne.resolve_left (not_ne_iff.mpr haz)
    have he' : u =ᶠ[𝓝 0] (fun z => (h z).re + ε * ‖τ‖ ^ 2) := by
      simpa [haz] using he
    have hs := line_slope_norm (hd haz) he'
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    simp only [norm_neg] at hs
    rw [haz]
    simp only [norm_zero]
    nlinarith
  · have hap : 0 < ‖a‖ := norm_pos_iff.mpr haz
    have h1 : 0 ≤ (fderiv ℝ u 0 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (fderiv ℝ u 0 Complex.I) ^ 2 := sq_nonneg _
    positivity

end KahlerExtension
