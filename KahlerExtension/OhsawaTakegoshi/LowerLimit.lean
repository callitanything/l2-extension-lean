module

public import KahlerExtension.OhsawaTakegoshi.LowerStep
public import KahlerExtension.Foundations.Pseudoconvex.RegularExhaustion
public import KahlerExtension.OhsawaTakegoshi.ExhaustLimit

/-!
# Passing lowered estimates to the full open set

For Lemma 2.3 the seed and its exponent may depend on the inner
set. Use the same cost bound throughout. No compatible choices on
overlaps and no boundary measure hypothesis are required.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {μ : Measure E} [μ.IsAddHaarMeasure] {w : E → ℂ}
  {u : E → ℝ} {t : ℝ} {B : ℝ≥0∞} {l : E →L[ℂ] ℂ}

/-- Let D be pseudoconvex, u continuous and plurisubharmonic on D, and w a function that vanishes
on the section and has on D constant differential l and disc factor at least t > 0. Assume that
every regular strict sublevel V with closure in D has the solution estimate `HasDiscSolutions`
and carries a holomorphic extension F of f with (m + 1) times its power mass at some exponent m
at most B < ∞. Both F and m may depend on V. Then f has a holomorphic extension to D with
weighted integral at most B. -/
theorem exists_extension_of_power_bounds {S : Type*} {ι : S → E} {f : S → ℂ}
    (hD : IsPseudoconvex D) (hu : ContinuousOn u D)
    (hp : IsPSHOn (fun z => (u z : EReal)) D)
    (hw : ∀ x ∈ D, HasFDerivAt w l x) (hι : ∀ y, w (ι y) = 0)
    (ht : 0 < t) (ha : ∀ x ∈ D, t ≤ discFactor w x) (hB : B < ⊤)
    (hs : ∀ V : Set E, IsRegularStrictSublevel V → closure V ⊆ D →
      HasDiscSolutions μ V w u l)
    (hseed : ∀ V : Set E, IsRegularStrictSublevel V → closure V ⊆ D →
      ∃ (m : ℕ) (F : E → ℂ), DifferentiableOn ℂ F V ∧ EqOn (F ∘ ι) f (ι ⁻¹' V) ∧
        ((m : ℝ≥0∞) + 1) * powerMass μ V w u m F ≤ B) :
    ∃ H : E → ℂ, DifferentiableOn ℂ H D ∧ EqOn (H ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D H (fun z => (u z : EReal)) ≤ B := by
  obtain ⟨V, hv, hc, hm, he⟩ := hD.regular_exhaustion
  apply exists_extension_of_exhaustion (ι := ι) (fun n => (hv n).isOpen) hm he hp hB
  intro n
  have hi : closure (V n) ⊆ D :=
    (hc n).trans ((subset_iUnion V (n+1)).trans he.subset)
  have hsub := subset_closure.trans hi
  obtain ⟨m, F, hF, hsec, hcost⟩ := hseed _ (hv n) hi
  have hf : powerMass μ (V n) w u m F < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (lt_of_le_of_lt hcost hB).ne (by simp)
  obtain ⟨H, hH, heq, hle⟩ := (hs _ (hv n) hi).lower_to_zero (hv n).isOpen
    (fun x hx => hw x (hsub hx)) (hu.mono hsub) ht (fun x hx => ha x (hsub hx)) hF hf
  refine ⟨H, hH, ?_, hle.trans hcost⟩
  intro y hy
  exact (heq (show ι y ∈ {z | w z = 0} from hι y)).trans (hsec hy)

end KahlerExtension
