module

public import KahlerExtension.OhsawaTakegoshi.ShiftMass
public import KahlerExtension.OhsawaTakegoshi.FactorSmooth

/-!
# Compare the two solutions by a holomorphic variation

A constant multiple of the holomorphic difference is a valid
competitor at the original exponent. The integrated square bound
then estimates the correction one level down.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {D : Set E} {μ : Measure E} {w G g : E → ℂ} {u : E → ℝ} {k : ℕ} {t : ℝ}

/-- Let G have finite power mass at exponent k + 1, minimal among all G - p with p holomorphic on
D, and let the disc factor be at least t > 0. If G / (1 - |w|²) - g is holomorphic on D, then the
mass of G at exponent k is at most the mass of g at exponent k + 2. -/
theorem normal_solution_compare (hD : IsOpen D)
    (hw : ContinuousOn w D) (hu : ContinuousOn u D) (ht : 0 < t)
    (ha : ∀ x ∈ D, t ≤ discFactor w x) (hg : ContinuousOn G D)
    (hfin : powerMass μ D w u (k+1) G < ⊤)
    (hmin : ∀ p : E → ℂ, DifferentiableOn ℂ p D →
        powerMass μ D w u (k+1) G ≤ powerMass μ D w u (k+1) (fun z => G z - p z))
    (hq : DifferentiableOn ℂ (fun z => G z / (discFactor w z : ℂ) - g z) D) :
    powerMass μ D w u k G ≤ powerMass μ D w u (k+2) g := by
  let q : E → ℂ := fun z => G z / (discFactor w z : ℂ) - g z
  have hq' : DifferentiableOn ℂ q D := hq
  have hm := hmin (fun z => (t : ℂ) * q z) (hq'.const_mul (t : ℂ))
  have hh := shift_powerMass (μ := μ) (q := q) hD.measurableSet hw hu hg ht ha hfin hm
  have heq : powerMass μ D w u k (fun z => G z - (discFactor w z : ℂ) * q z) =
      powerMass μ D w u (k + 2) g := by
    unfold powerMass
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have hη : 0 < discFactor w z := lt_of_lt_of_le ht (ha z hz)
    have hη0 : (discFactor w z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hη
    have hid : G z - (discFactor w z : ℂ) * q z = (discFactor w z : ℂ) * g z := by
      dsimp [q]
      field_simp
      ring
    rw [hid]
    congr 1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, pow_add]
    ring
  rw [heq] at hh
  exact hh

end KahlerExtension
