module

public import KahlerExtension.Foundations.WeightedIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Fatou's lemma for varying singular weights

For the approximation following Lemma 2.3 pass to the limit in the data
and the weights together. At a zero of the limiting function the pole
convention gives the required lower bound even where multiplication is
discontinuous.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace KahlerExtension

/-- The weighted density is lower semicontinuous along convergent sequences. If f n → z and w
n → t in the extended reals, then `weightedDensity z t` is at most the lower limit of the
densities. The density is 0 at a zero of the function, even where the weight is -∞. -/
theorem weightedDensity_le_liminf {f : ℕ → ℂ} {w : ℕ → EReal} {z : ℂ} {t : EReal}
    (hf : Tendsto f atTop (𝓝 z)) (hw : Tendsto w atTop (𝓝 t)) :
    weightedDensity z t ≤ liminf (fun n => weightedDensity (f n) (w n)) atTop := by
  by_cases hz : z = 0
  · simp [hz]
  · have ha : Tendsto (fun n => ENNReal.ofReal (‖f n‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖z‖ ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf.norm.pow 2)
    have hb : Tendsto (fun n => EReal.exp (-w n)) atTop (𝓝 (EReal.exp (-t))) :=
      ENNReal.continuous_exp.continuousAt.tendsto.comp hw.neg
    have hp : ENNReal.ofReal (‖z‖ ^ 2) ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    have ht := ENNReal.Tendsto.mul ha (Or.inl hp) hb (Or.inr ENNReal.ofReal_ne_top)
    have heq := ht.liminf_eq
    simpa [weightedDensity] using heq.symm.le

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}

/-- Fatou's lemma for varying functions and weights. If fₙ → g and wₙ → u pointwise on the
measurable set D, the densities are almost everywhere measurable, and the weighted integrals of
fₙ with weight wₙ are at most C for all large n, then the weighted integral of g with weight u is
at most C. -/
theorem weightedIntegral_le_of_tendsto (hD : MeasurableSet D)
    {f : ℕ → E → ℂ} {w : ℕ → E → EReal} {g : E → ℂ} {u : E → EReal} {C : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (fun z => weightedDensity (f n z) (w n z)) (μ.restrict D))
    (hf : ∀ z ∈ D, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hw : ∀ z ∈ D, Tendsto (fun n => w n z) atTop (𝓝 (u z)))
    (hb : ∀ᶠ n in atTop, weightedIntegral μ D (f n) (w n) ≤ C) :
    weightedIntegral μ D g u ≤ C := by
  calc
    weightedIntegral μ D g u ≤
        ∫⁻ z in D, liminf (fun n => weightedDensity (f n z) (w n z)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD] with z hz
      exact weightedDensity_le_liminf (hf z hz) (hw z hz)
    _ ≤ liminf (fun n => weightedIntegral μ D (f n) (w n)) atTop :=
      lintegral_liminf_le' hm
    _ ≤ C := liminf_le_of_frequently_le' hb.frequently

end KahlerExtension
