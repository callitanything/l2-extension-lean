module

public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Levi.LeviHarmonic

/-!
# A quadratic perturbation of a harmonic function

The Levi value of the expression obtained by restricting
the contact function in Lemma 5.6 to a line.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

/-- If u(z) = Re h(z) + ε |τ + z a|² near 0 with h analytic at 0, then the Levi form of u at 0 in
the direction 1 is ε |a|². -/
theorem leviValue_profile {u : ℂ → ℝ} {h : ℂ → ℂ} {ε : ℝ} {τ a : ℂ}
    (ha : AnalyticAt ℂ h 0)
    (he : u =ᶠ[𝓝 0] (fun z => (h z).re + ε * ‖τ + z * a‖ ^ 2)) :
    leviValue u 0 1 = ε * ‖a‖ ^ 2 := by
  let q : ℂ → ℝ := fun z => ‖τ + z * a‖ ^ 2
  have hh : ContDiffAt ℝ 2 (fun z => (h z).re) 0 :=
    Complex.reCLM.contDiff.comp_contDiffAt 0 ((show ContDiffAt ℂ 2 h 0 from ha.contDiffAt).restrict_scalars ℝ)
  have hq : ContDiffAt ℝ 2 q 0 := by
    have hlin : ContDiff ℝ 2 (fun z : ℂ => τ + z * a) := by fun_prop
    exact hlin.contDiffAt.norm_sq ℂ
  have hbase : ContDiffAt ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) τ := by
    exact (contDiff_id : ContDiff ℝ 2 (fun z : ℂ => z)).contDiffAt.norm_sq ℂ
  have hqv : leviValue q 0 1 = ‖a‖ ^ 2 := by
    have hline := leviValue_line hbase a
    have hnorm := leviValue_norm_sub_sq (0 : ℂ) τ a
    simpa [q] using hline.trans (by simpa using hnorm)
  have hmain : leviValue (fun z : ℂ => (h z).re + ε * q z) 0 1 = ε * ‖a‖ ^ 2 := by
    rw [leviValue_add hh (contDiffAt_const.mul hq), leviValue_const_mul ε hq,
      leviValue_real_part ha, hqv]
    ring
  have he' : fderiv ℝ u =ᶠ[𝓝 (0 : ℂ)] fderiv ℝ (fun z => (h z).re + ε * ‖τ + z * a‖ ^ 2) := he.fderiv
  have hder := he'.fderiv_eq (𝕜 := ℝ)
  unfold leviValue secondReal
  rw [hder]
  exact hmain

end KahlerExtension
