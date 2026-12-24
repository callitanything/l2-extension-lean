module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import KahlerExtension.Foundations.Weak.HolSmooth

/-!
# Smooth quotients in a normal coordinate

The positive disc factor and its reciprocal powers are real smooth
on every open set where the normal coordinate is holomorphic and
has modulus less than one.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {w G : E → ℂ}

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The disc factor 1 - |w|², read as a complex number, equals 1 - w w̄. -/
theorem discFactor_complex (w : E → ℂ) (x : E) :
    (discFactor w x : ℂ) = 1 - w x * conj (w x) := by
  simp [discFactor, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

/-- If w is holomorphic on the open set D with positive disc factor there, and G is real smooth
on D, then the quotient of G by any power of the disc factor is real smooth on D. -/
theorem div_discFactor_smooth (hD : IsOpen D) (hw : DifferentiableOn ℂ w D)
    (ha : ∀ x ∈ D, 0 < discFactor w x) (hG : ContDiffOn ℝ ∞ G D) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z => G z / (discFactor w z : ℂ) ^ m) D := by
  have hs := holomorphic_contDiffOn hD hw
  have hc : ContDiffOn ℝ ∞ (fun z => conj (w z)) D :=
    Complex.conjCLE.contDiff.comp_contDiffOn hs
  have hd : ContDiffOn ℝ ∞ (fun z => (discFactor w z : ℂ)) D := by
    simp_rw [discFactor_complex]
    exact contDiffOn_const.sub (hs.mul hc)
  simp_rw [div_eq_mul_inv]
  exact hG.mul ((hd.pow m).inv (fun z hz => pow_ne_zero m (by exact_mod_cast (ha z hz).ne')))

end KahlerExtension
