module

public import KahlerExtension.Foundations.Levi.LeviHarmonic
public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Levi.LeviNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithm along a radial line

The growth estimate used in the capacity criterion of Lemma 2.2
tests the Levi form of the log radius on a single complex line.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {p : E}

/-- At every point `x` ≠ `p` the function log ‖z - p‖ is twice continuously differentiable, and its
Levi form vanishes in the radial direction `x - p`. -/
theorem radial_log_levi {x : E} (hx : x ≠ p) :
    ContDiffAt ℝ 2 (fun z : E => Real.log ‖z - p‖) x ∧
      leviValue (fun z : E => Real.log ‖z - p‖) x (x - p) = 0 := by
  have hx0 : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : ContDiffAt ℝ ∞ (fun z : E => ‖z - p‖) x :=
    (contDiff_id.sub contDiff_const).contDiffAt.norm ℂ hx0
  have hsmooth : ContDiffAt ℝ 2 (fun z : E => Real.log ‖z - p‖) x :=
    (hnorm.log (norm_ne_zero_iff.mpr hx0)).of_le (by simp)
  refine ⟨hsmooth, ?_⟩
  let h : ℂ → ℂ := fun z => Complex.log (1 + z) + (Real.log ‖x - p‖ : ℂ)
  have hone : AnalyticAt ℂ Complex.log 1 := by
    apply DifferentiableOn.analyticAt (s := Complex.slitPlane)
    · intro z hz
      exact (Complex.differentiableAt_log hz).differentiableWithinAt
    · exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hlog : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 + z)) 0 := by
    have hone' : AnalyticAt ℂ Complex.log ((fun z : ℂ => 1 + z) 0) := by simpa using hone
    exact hone'.comp (analyticAt_const.add analyticAt_id)
  have ha : AnalyticAt ℂ h 0 := hlog.add analyticAt_const
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, 1 + z ≠ 0 := by
    have hc : Continuous (fun z : ℂ => 1 + z) := by fun_prop
    exact hc.continuousAt.eventually_ne (by simp)
  have he : (fun z : ℂ => Real.log ‖x + z • (x - p) - p‖) =ᶠ[𝓝 0]
      (fun z => (h z).re) := by
    filter_upwards [hnear] with z hz
    have hvec : x + z • (x - p) - p = (1 + z) • (x - p) := by
      simp only [add_smul, one_smul]
      module
    rw [hvec, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hx0)]
    simp [h, Complex.log_re]
  have hd : fderiv ℝ (fderiv ℝ (fun z : ℂ => Real.log ‖x + z • (x - p) - p‖)) 0 =
      fderiv ℝ (fderiv ℝ (fun z : ℂ => (h z).re)) 0 :=
    he.fderiv.fderiv_eq
  have hline := leviValue_line hsmooth (x - p)
  have hzero := leviValue_real_part ha
  rw [← hline]
  unfold leviValue secondReal at hzero ⊢
  rw [hd]
  exact hzero

end KahlerExtension
