module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lower semicontinuity of rotational means

The proof of locality in Lemma 5.2 uses a nonnegative extended
integral, including discs on which the function is identically a pole.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- Average a function over rotations of its argument. -/
def radialMean (w : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ a : Circle, w ((a : ℂ) * z) ∂circleLaw

/-- The rotational mean of `w` at the origin is `w 0`. -/
theorem radialMean_zero (w : ℂ → ℝ≥0∞) : radialMean w 0 = w 0 := by
  simp [radialMean]

/-- At a point of absolute value one, the rotational mean of `w` is its mean over the unit
circle. -/
theorem radialMean_unit (w : ℂ → ℝ≥0∞) {z : ℂ} (hz : ‖z‖ = 1) :
    radialMean w z = ∫⁻ a : Circle, w (a : ℂ) ∂circleLaw := by
  let c : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
  have hp := (circleLaw_mul c).lintegral_comp_emb (Homeomorph.mulLeft c).measurableEmbedding
    (fun a : Circle => w (a : ℂ))
  change (∫⁻ a : Circle, w ((c * a : Circle) : ℂ) ∂circleLaw) = _ at hp
  simp only [Circle.coe_mul] at hp
  change (∫⁻ a : Circle, w (z * (a : ℂ)) ∂circleLaw) = _ at hp
  simpa only [radialMean, mul_comm] using hp

/-- The rotational mean of a lower semicontinuous function is lower semicontinuous. -/
theorem lowerSemicontinuous_radialMean {w : ℂ → ℝ≥0∞} (hw : LowerSemicontinuous w) :
    LowerSemicontinuous (radialMean w) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro z
  unfold radialMean
  calc
    _ ≤ ∫⁻ a : Circle, liminf (fun y : ℂ => w ((a : ℂ) * y)) (𝓝 z) ∂circleLaw := by
      apply lintegral_mono
      intro a
      exact (lowerSemicontinuous_iff_le_liminf.mp
        (hw.comp (continuous_const.mul continuous_id))) z
    _ ≤ _ := lintegral_liminf_le' (fun y =>
      (hw.measurable.comp ((continuous_subtypeVal.mul_const y).measurable)).aemeasurable)

/-- Let `w` be measurable, and suppose that for every rotation `a` the mean of `w` over the circle
with center `a z` and radius vector `a v` is at most `w (a z)`. Then the mean of `radialMean w`
over the circle with center `z` and radius vector `v` is at most `radialMean w z`. -/
theorem lintegral_radialMean_le {w : ℂ → ℝ≥0∞} (hw : Measurable w) {z v : ℂ}
    (h : ∀ a : Circle, (∫⁻ b : Circle,
        w ((a : ℂ) * z + (b : ℂ) * ((a : ℂ) * v)) ∂circleLaw) ≤ w ((a : ℂ) * z)) :
    (∫⁻ b : Circle, radialMean w (z + (b : ℂ) * v) ∂circleLaw) ≤ radialMean w z := by
  have hm : Measurable (fun p : Circle × Circle =>
      w ((p.2 : ℂ) * z + (p.1 : ℂ) * ((p.2 : ℂ) * v))) := by
    apply hw.comp
    fun_prop
  have hswap := lintegral_lintegral_swap (μ := circleLaw) (ν := circleLaw)
    (f := fun b a : Circle => w ((a : ℂ) * z + (b : ℂ) * ((a : ℂ) * v))) hm.aemeasurable
  unfold radialMean
  have heq : ∀ (b a : Circle), w ((a : ℂ) * (z + (b : ℂ) * v)) =
      w ((a : ℂ) * z + (b : ℂ) * ((a : ℂ) * v)) := by
    intro b a
    congr 1
    ring
  simp_rw [heq]
  rw [hswap]
  exact lintegral_mono h

end KahlerExtension
