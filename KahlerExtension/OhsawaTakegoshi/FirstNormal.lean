module

public import KahlerExtension.OhsawaTakegoshi.DiscSolutions
public import KahlerExtension.OhsawaTakegoshi.PowerBounds
public import KahlerExtension.OhsawaTakegoshi.LowerMass
public import KahlerExtension.OhsawaTakegoshi.NormalHol
public import KahlerExtension.OhsawaTakegoshi.FactorSmooth

/-!
# The first solution and the corrected extension

The minimal solution of the directional equation with a holomorphic right hand side, and the
holomorphic function corrected by it. The minimality is part of the conclusion because the second
estimate in the finite step uses it.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {μ : Measure E} {w F : E → ℂ} {u : E → ℝ} {k : ℕ}
  {t : ℝ} {l : E →L[ℂ] ℂ}

/-- Assume `HasDiscSolutions` on the open set D, where w has constant differential l and disc
factor at least t > 0. Let F be holomorphic on D with finite power mass at exponent k + 1. Then
there is a smooth G with `barD G x v = 2 F(x) conj (l v)` and finite mass at exponent k + 1 that
is minimal among all G - p with p holomorphic. The function H = (1 - |w|²) F + w G is
holomorphic, and its mass at exponent k is at most the mass of F at exponent k + 1 plus the mass
of G at exponent k. -/
theorem HasDiscSolutions.first_normal (hs : HasDiscSolutions μ D w u l)
    (hD : IsOpen D) (hw : ∀ x ∈ D, HasFDerivAt w l x)
    (hu : ContinuousOn u D) (ht : 0 < t) (ha : ∀ x ∈ D, t ≤ discFactor w x)
    (hF : DifferentiableOn ℂ F D) (hfin : powerMass μ D w u (k+1) F < ⊤) :
    ∃ G H : E → ℂ, ContDiffOn ℝ ∞ G D ∧
      (∀ x ∈ D, ∀ v, barD G x v = 2 * F x * conj (l v)) ∧
      powerMass μ D w u (k+1) G < ⊤ ∧
      (∀ p : E → ℂ, DifferentiableOn ℂ p D →
        powerMass μ D w u (k+1) G ≤ powerMass μ D w u (k+1) (fun z => G z - p z)) ∧
      DifferentiableOn ℂ H D ∧ (∀ x, H x = (discFactor w x : ℂ) * F x + w x * G x) ∧
      powerMass μ D w u k H ≤ powerMass μ D w u (k+1) F + powerMass μ D w u k G := by
  have ha0 (z : E) (hz : z ∈ D) : 0 ≤ discFactor w z := le_trans ht.le (ha z hz)
  have hzero : powerMass μ D w u 0 F < ⊤ := by
    have hdown : ∀ j : ℕ, powerMass μ D w u (j + 1) F < ⊤ → powerMass μ D w u 0 F < ⊤ := by
      intro j
      induction j with
      | zero => intro hh; exact powerMass_finite_down hD.measurableSet ht ha hh
      | succ j ih => intro hh; exact ih (powerMass_finite_down hD.measurableSet ht ha hh)
    exact hdown k hfin
  have hmore : powerMass μ D w u (k + 3) F < ⊤ :=
    lt_of_le_of_lt (powerMass_le hD.measurableSet ha0) hzero
  have hFs := holomorphic_contDiffOn hD hF
  have hbar (x : E) (hx : x ∈ D) (v : E) (_ : l v = 0) : barD F x v = 0 :=
    barD_eq_zero ((hF x hx).differentiableAt (hD.mem_nhds hx)) v
  obtain ⟨G, hG, hGbar, hGest, hmin⟩ := hs k F hFs hbar hmore
  have hGfin : powerMass μ D w u (k + 1) G < ⊤ := by
    have hh : powerMass μ D w u (k + 1) G ≤
        ((k : ℝ≥0∞) + 1) * powerMass μ D w u (k + 1) G := by
      calc
        _ = 1 * powerMass μ D w u (k + 1) G := by simp
        _ ≤ _ := by gcongr; simp
    exact lt_of_le_of_lt (hh.trans hGest) hmore
  let p : E → ℂ := fun z => conj (w z) * F z - G z
  have hp : DifferentiableOn ℂ p D := by
    intro x hx
    exact (hol_conj_sub (hw x hx) ((hF x hx).differentiableAt (hD.mem_nhds hx))
      (((hG.differentiableOn (by simp)) x hx).differentiableAt (hD.mem_nhds hx))
      (hGbar x hx)).differentiableWithinAt
  let H : E → ℂ := fun z => (discFactor w z : ℂ) * F z + w z * G z
  have heq (z : E) : H z = F z - w z * p z := by
    dsimp [H, p]
    rw [discFactor_complex]
    ring
  have hHol : DifferentiableOn ℂ H D := by
    have hw' : DifferentiableOn ℂ w D := fun x hx => (hw x hx).differentiableAt.differentiableWithinAt
    have hh := hF.sub (hw'.mul hp)
    apply hh.congr
    intro x hx
    exact heq x
  refine ⟨G, H, hG, hGbar, hGfin, hmin, hHol, fun x => rfl, ?_⟩
  have hwd : DifferentiableOn ℂ w D := fun x hx => (hw x hx).differentiableAt.differentiableWithinAt
  have hwc : ContinuousOn w D := hwd.continuousOn
  have hh := lower_powerMass (μ := μ) (ρ := u) (k := k) (p := p) hD.measurableSet hwc hu hF.continuousOn ha0
  have hH : H = fun z => F z - w z * p z := funext heq
  have hGid : (fun z => conj (w z) * F z - p z) = G := by
    funext z
    dsimp [p]
    ring
  rw [← hH, hGid] at hh
  exact hh

end KahlerExtension
