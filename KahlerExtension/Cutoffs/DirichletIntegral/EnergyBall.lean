module

public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalCut
public import KahlerExtension.Foundations.Current.CoeffTrace

/-!
# A common ball for the cutoff estimates

The first step of Lemma 3.4(b). Locally integrable coefficients give a
ball with finite trace mass. By Lemma 3.1(b), the complement of the domain
is null there and the energies of the cutoffs tend to zero. Lemma 6.3
applies this at a contact point.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {W D : Set E} {p : E} {N : Set E} {A : E → E →L[ℂ] E}

/-- Let the form be continuous and nonnegative on the open set D, with cutoffs as in Lemma 3.1(a)
and coefficients locally integrable up to the points of N. For p in N ∩ closure D and a
neighborhood W of p, there is a ball about p inside W whose part outside D is null and which has
an energy cutoff sequence for D. -/
theorem energy_ball (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v : E, 0 ≤ formValue (A z) v)
    (hc : HasSmoothCutoffs D A)
    (hm : HasLocalCoefficients (complexVolume E) D N A)
    (hpN : p ∈ N) (hpD : p ∈ closure D) (hW : W ∈ 𝓝 p) :
    ∃ R : ℝ, 0 < R ∧ ball p R ⊆ W ∧ complexVolume E (ball p R \ D) = 0 ∧
      ∃ χ : ℕ → E → ℝ, IsEnergyCutoffSequence D (ball p R) χ := by
  let b := stdOrthonormalBasis ℂ E
  obtain ⟨V, hV, hpV, hmass⟩ := hm.trace b p ⟨hpN, hpD⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hV.mem_nhds hpV))
  have hRW : ball p R ⊆ W := hRsub.trans inter_subset_left
  have hRV : ball p R ⊆ V := hRsub.trans inter_subset_right
  have hmass' : (∫⁻ z in ball p R ∩ D,
      ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂complexVolume E) < (⊤ : ℝ≥0∞) := by
    exact lt_of_le_of_lt (lintegral_mono_set (inter_subset_inter_left D hRV)) hmass
  have hne : (ball p R ∩ D).Nonempty := by
    obtain ⟨z, hzball, hzD⟩ := (mem_closure_iff_nhds.mp hpD) (ball p R) (ball_mem_nhds p hR)
    exact ⟨z, hzball, hzD⟩
  have hnull : complexVolume E (ball p R \ D) = 0 :=
    (hc.removal hD hA hp b isOpen_ball (convex_ball p R) hne hmass').1
  exact ⟨R, hR, hRW, hnull, hc.energy_sequence hD isOpen_ball hnull b hmass'⟩

end KahlerExtension
