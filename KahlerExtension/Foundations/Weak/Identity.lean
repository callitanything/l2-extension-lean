module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Basic

/-!
# Holomorphic uniqueness on a convex open set

For the regularization argument for Lemma 3.1(b) of the manuscript, apply
one-variable uniqueness on each complex line through an interior point of
agreement. No connectedness of the original punctured set is required.
-/

public section

open Set Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : Set E} {f g : E → ℂ} {a : E}

/-- Two holomorphic functions on a convex open set `B` that agree in a neighborhood of a point of
`B` agree on `B`. -/
theorem eqOn_of_eventuallyEq_convex (hB : IsOpen B) (hc : Convex ℝ B)
    (ha : a ∈ B) (hf : DifferentiableOn ℂ f B) (hg : DifferentiableOn ℂ g B)
    (he : f =ᶠ[𝓝 a] g) : EqOn f g B := by
  intro x hx
  let φ : ℂ → E := fun z => a + z • (x - a)
  let U : Set ℂ := φ ⁻¹' B
  have hφ : Differentiable ℂ φ := by
    dsimp [φ]
    fun_prop
  have hU : IsOpen U := hB.preimage hφ.continuous
  have hcv : Convex ℝ U := by
    intro z hz w hw r t hr ht hrt
    change a + (r • z + t • w) • (x - a) ∈ B
    have hh := hc hz hw hr ht hrt
    change r • (a + z • (x - a)) + t • (a + w • (x - a)) ∈ B at hh
    convert hh using 1
    simp only [add_smul, smul_add, smul_assoc]
    have hsum : r • a + t • a = a := by rw [← add_smul, hrt, one_smul]
    calc
      _ = (r • a + t • a) + (r • (z • (x - a)) + t • (w • (x - a))) := by rw [hsum]
      _ = _ := by abel
  have h0 : (0 : ℂ) ∈ U := by simpa [U, φ] using ha
  have h1 : (1 : ℂ) ∈ U := by simpa [U, φ] using hx
  have hf' : DifferentiableOn ℂ (f ∘ φ) U := hf.comp hφ.differentiableOn (fun _ h => h)
  have hg' : DifferentiableOn ℂ (g ∘ φ) U := hg.comp hφ.differentiableOn (fun _ h => h)
  have he' : f ∘ φ =ᶠ[𝓝 0] g ∘ φ := by
    apply he.comp_tendsto
    simpa [φ] using hφ.continuous.continuousAt.tendsto (x := 0)
  have heq := (hf'.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg'.analyticOnNhd hU) hcv.isPreconnected h0 he'
  simpa [φ] using heq h1

end KahlerExtension
