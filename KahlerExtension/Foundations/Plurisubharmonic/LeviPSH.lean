module

public import KahlerExtension.Foundations.Levi.LeviMean
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# A smooth criterion for plurisubharmonicity

Apply the one-variable test to each affine disc used for the
representative of Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- A real function of class `C²` on the whole space whose Levi form is nonnegative at every point
of `U` is plurisubharmonic on `U`. -/
theorem isPSHOn_of_levi {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : ∀ z ∈ U, ∀ v : E, 0 ≤ leviValue f z v) :
    IsPSHOn (fun z => (f z : EReal)) U := by
  refine ⟨(continuous_coe_real_ereal.comp hf.continuous).upperSemicontinuous.upperSemicontinuousOn _,
    ?_, ?_⟩
  · intro z hz
    exact EReal.coe_lt_top _
  · intro x v hdisc M hM
    let L : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ v
    let g : ℂ → ℝ := fun z => f (x + z • v)
    have hmap : ContDiff ℝ 2 (fun z : ℂ => x + z • v) := by
      change ContDiff ℝ 2 (fun z : ℂ => x + L z)
      exact contDiff_const.add (L.restrictScalars ℝ).contDiff
    have hg : ContDiff ℝ 2 g := hf.comp hmap
    have hlev (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ leviValue g z 1 := by
      have hh := leviValue_affine x L z 1 (hf.contDiffAt)
      have hzU := hdisc z hz.le
      have h := hs (x + z • v) hzU v
      have he : leviValue g z 1 = leviValue f (x + z • v) v := by
        simpa [g, L] using hh
      rw [he]
      exact h
    have hmean := submean_disc hg hlev
    have hx : g 0 ≤ M := by
      have hh := hM 0 (by simp)
      change (f (x + (0 : ℂ) • v) : EReal) ≤ (M : EReal) at hh
      have hh' : f (x + (0 : ℂ) • v) ≤ M := by exact_mod_cast hh
      simpa [g] using hh'
    have hcircle (a : Circle) : g (0 + (a : ℂ) * 1) ≤ M := by
      have hh := hM a (by simp)
      change (f (x + (a : ℂ) • v) : EReal) ≤ (M : EReal) at hh
      have hh' : f (x + (a : ℂ) • v) ≤ M := by exact_mod_cast hh
      simpa [g] using hh'
    have hd := (deficit_mean_iff hg.continuous 1 hx hcircle).2 hmean
    simpa [g, deficit, smul_eq_mul, Function.comp_def] using hd

end KahlerExtension
