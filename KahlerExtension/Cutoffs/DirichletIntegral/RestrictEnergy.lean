module

public import KahlerExtension.Cutoffs.DirichletIntegral.DualDirection
public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalCut

/-!
# Restriction of the bounds

Use a smaller open ball for the last test in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N V : Set E} {u : E → ℝ} {v : E} {χ : ℕ → E → ℝ}

/-- A dual bound on N restricts to every subset V of N. -/
theorem HasDualBound.mono (h : HasDualBound N u v) (hV : V ⊆ N) :
    HasDualBound V u v := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun φ hφ hφ' g hg hgc hs => h φ hφ hφ' g hg hgc (hs.trans hV)⟩

/-- An energy cutoff sequence for the testing set N is one for every subset V of N. -/
theorem IsEnergyCutoffSequence.mono (h : IsEnergyCutoffSequence D N χ) (hV : V ⊆ N) :
    IsEnergyCutoffSequence D V χ := by
  refine ⟨h.1, ae_mono (Measure.restrict_mono hV le_rfl) h.2.1, ?_⟩
  intro w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2.2 w)
  · exact fun n => integral_nonneg fun z => sq_nonneg _
  intro n
  have hc : Continuous (fun z => (fderiv ℝ (χ n) z w) ^ 2) :=
    ((h.1 n).1.continuous_fderiv (by simp) |>.clm_apply continuous_const).pow 2
  have hs : HasCompactSupport (fun z => (fderiv ℝ (χ n) z w) ^ 2) :=
    by
      simp_rw [pow_two]
      exact ((h.1 n).2.1.fderiv_apply ℝ w).mul_left
  exact setIntegral_mono_set (hc.integrable_of_hasCompactSupport hs).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hV _)

end KahlerExtension
