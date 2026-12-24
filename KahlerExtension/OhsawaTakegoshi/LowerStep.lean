module

public import KahlerExtension.OhsawaTakegoshi.FirstNormal
public import KahlerExtension.OhsawaTakegoshi.SecondNormal
public import KahlerExtension.OhsawaTakegoshi.NormalComparison
public import KahlerExtension.OhsawaTakegoshi.PowerArithmetic

/-!
# Lower one power of the normal weight

Chen's inequalities (2) at exponents k + 1 and k give a new
holomorphic function with unchanged section values. The directional
solution estimate is an explicit hypothesis.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {μ : Measure E} {w F : E → ℂ} {u : E → ℝ} {k m : ℕ}
  {t : ℝ} {l : E →L[ℂ] ℂ}

/-- One weight-lowering step, assuming `HasDiscSolutions` on the open set D, where w has constant
differential l and disc factor at least t > 0. A holomorphic F with finite power mass at exponent
k + 1 can be replaced by a holomorphic H that agrees with F on the zero set of w and satisfies
(k + 1) mass_k(H) ≤ (k + 2) mass_{k+1}(F), where mass_k is the power mass at exponent k. -/
theorem HasDiscSolutions.lower_step (hs : HasDiscSolutions μ D w u l)
    (hD : IsOpen D) (hw : ∀ x ∈ D, HasFDerivAt w l x)
    (hu : ContinuousOn u D) (ht : 0 < t) (ha : ∀ x ∈ D, t ≤ discFactor w x)
    (hF : DifferentiableOn ℂ F D) (hfin : powerMass μ D w u (k+1) F < ⊤) :
    ∃ H : E → ℂ, DifferentiableOn ℂ H D ∧ EqOn H F {z | w z = 0} ∧
      ((k : ℝ≥0∞) + 1) * powerMass μ D w u k H ≤
        ((k : ℝ≥0∞) + 2) * powerMass μ D w u (k+1) F := by
  obtain ⟨G, H, hg, hbar, hfg, hmin, hH, he, hle⟩ :=
    hs.first_normal hD hw hu ht ha hF hfin
  have hb := powerMass_finite_down hD.measurableSet ht ha hfg
  have hx := lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin, hb⟩)
  obtain ⟨g, hq, hcost⟩ :=
    hs.second_normal hD hw (fun z hz => ht.trans_le (ha z hz)) hg hbar hH he hx
  have hwc : ContinuousOn w D := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hcomp := normal_solution_compare hD hwc hu ht ha hg.continuousOn hfg hmin hq
  refine ⟨H, hH, ?_, lower_power_arithmetic k hfin hb hle ?_⟩
  · intro x hx
    change w x = 0 at hx
    simp [he x, discFactor, hx]
  · exact (mul_le_mul_right hcomp _).trans hcost

/-- Iterated weight lowering, under the assumptions of `HasDiscSolutions.lower_step`. A
holomorphic F with finite power mass at exponent m can be replaced by a holomorphic H that agrees
with F on the zero set of w and whose weighted integral, without the disc factor, is at most
m + 1 times the power mass of F at exponent m. -/
theorem HasDiscSolutions.lower_to_zero (hs : HasDiscSolutions μ D w u l)
    (hD : IsOpen D) (hw : ∀ x ∈ D, HasFDerivAt w l x)
    (hu : ContinuousOn u D) (ht : 0 < t) (ha : ∀ x ∈ D, t ≤ discFactor w x)
    (hF : DifferentiableOn ℂ F D) (hfin : powerMass μ D w u m F < ⊤) :
    ∃ H : E → ℂ, DifferentiableOn ℂ H D ∧ EqOn H F {z | w z = 0} ∧
      weightedIntegral μ D H (fun z => (u z : EReal)) ≤
        ((m : ℝ≥0∞) + 1) * powerMass μ D w u m F := by
  let P := fun g : E → ℂ => DifferentiableOn ℂ g D ∧ EqOn g F {z | w z = 0}
  have step (k : ℕ) (f : E → ℂ) (hf : P f) (hb : powerMass μ D w u (k+1) f < ⊤) :
      ∃ g : E → ℂ, P g ∧ ((k : ℝ≥0∞) + 1) * powerMass μ D w u k g ≤
        ((k : ℝ≥0∞) + 2) * powerMass μ D w u (k+1) f := by
    obtain ⟨g, hg, he, hle⟩ := hs.lower_step hD hw hu ht ha hf.1 hb
    exact ⟨g, ⟨hg, he.trans hf.2⟩, hle⟩
  obtain ⟨H, ⟨hH, he⟩, hle⟩ := lower_power_iterate (P := P) (powerMass μ D w u)
    step m F ⟨hF, fun _ _ => rfl⟩ hfin
  rw [powerMass_zero] at hle
  exact ⟨H, hH, he, hle⟩

end KahlerExtension
