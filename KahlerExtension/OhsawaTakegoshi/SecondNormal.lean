module

public import KahlerExtension.OhsawaTakegoshi.DiscSolutions
public import KahlerExtension.OhsawaTakegoshi.PowerBounds
public import KahlerExtension.OhsawaTakegoshi.NormalHol
public import KahlerExtension.OhsawaTakegoshi.FactorSmooth
public import KahlerExtension.OhsawaTakegoshi.NormalCauchy

/-!
# The second normal equation

Apply the solution estimate one exponent higher. The difference
of the two solutions after division is holomorphic by (1) of
Chen, arXiv:2612.27301v1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {μ : Measure E} {w F G H : E → ℂ} {u : E → ℝ}
  {k : ℕ} {l : E →L[ℂ] ℂ}

/-- Assume `HasDiscSolutions` on the open set D, where w has constant differential l and positive
disc factor. Let G be smooth with `barD G x v = 2 F(x) conj (l v)` on D, and let H = (1 - |w|²)
F + w G be holomorphic with finite power mass at exponent k. Then there is g such that
G / (1 - |w|²) - g is holomorphic on D and k + 2 times the power mass of g at exponent k + 2 is
at most the mass of H at exponent k. -/
theorem HasDiscSolutions.second_normal (hs : HasDiscSolutions μ D w u l)
    (hD : IsOpen D) (hw : ∀ x ∈ D, HasFDerivAt w l x)
    (ha : ∀ x ∈ D, 0 < discFactor w x)
    (hg : ContDiffOn ℝ ∞ G D)
    (hbar : ∀ x ∈ D, ∀ v, barD G x v = 2 * F x * conj (l v))
    (hH : DifferentiableOn ℂ H D)
    (he : ∀ x, H x = (discFactor w x : ℂ) * F x + w x * G x)
    (hfin : powerMass μ D w u k H < ⊤) :
    ∃ g : E → ℂ, DifferentiableOn ℂ (fun z => G z / (discFactor w z : ℂ) - g z) D ∧
      ((k : ℝ≥0∞) + 2) * powerMass μ D w u (k+2) g ≤ powerMass μ D w u k H := by
  let b : E → ℂ := fun z => H z / (discFactor w z : ℂ) ^ 2
  have hwD : DifferentiableOn ℂ w D := fun x hx => (hw x hx).differentiableAt.differentiableWithinAt
  have hb : ContDiffOn ℝ ∞ b D :=
    div_discFactor_smooth hD hwD ha (holomorphic_contDiffOn hD hH) 2
  have ht : ∀ x ∈ D, ∀ v, l v = 0 → barD b x v = 0 := by
    intro x hx v hv
    exact barD_tangent_div (hw x hx) (ha x hx) (hH x hx |>.differentiableAt (hD.mem_nhds hx)) v hv
  have hmass : powerMass μ D w u ((k+1)+3) b = powerMass μ D w u k H := by
    have h1 := powerMass_div_factor (D := D) (μ := μ) (w := w) (u := u)
      (k := k+2) (F := fun z => H z / (discFactor w z : ℂ)) hD.measurableSet ha
    have h2 := powerMass_div_factor (D := D) (μ := μ) (w := w) (u := u)
      (k := k) (F := H) hD.measurableSet ha
    simpa [b, div_div, pow_two, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1.trans h2
  obtain ⟨g, hgs, hgb, hbound, _⟩ := hs (k+1) b hb ht (by rw [hmass]; exact hfin)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    have hgx : DifferentiableAt ℝ G x :=
      (hg.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
    have hq : DifferentiableAt ℝ (fun z => G z / (discFactor w z : ℂ)) x := by
      have hh := div_discFactor_smooth hD hwD ha hg 1
      have hd := (hh.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
      simpa using hd
    have hgg : DifferentiableAt ℝ g x :=
      (hgs.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
    apply (hol_sub_of_barD_eq hq hgg ?_).differentiableWithinAt
    intro v
    rw [barD_normal_quotient (hw x hx) (ha x hx) hgx (hbar x hx) v, hgb x hx v]
    simp [b, he x]
  · rw [hmass] at hbound
    convert hbound using 1; norm_num [Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc]

end KahlerExtension
