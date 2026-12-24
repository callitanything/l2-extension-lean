module

public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
public import KahlerExtension.Foundations.Plurisubharmonic.IntegrableDeficit

/-!
# Global poles and null sets

Normalize the poles used in Lemma 6.1 at a finite point. No
measurability assumption on the subset of the pole locus is needed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S K : Set E} {ψ : E → EReal}

/-- Pluripolarity witnessed by a single global plurisubharmonic
function, finite somewhere. -/
def IsPluripolar (S : Set E) : Prop :=
  ∃ ψ : E → EReal, IsPSHOn ψ univ ∧ (∃ y, ψ y ≠ ⊥) ∧ ∀ z ∈ S, ψ z = ⊥

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A subset of a pluripolar set is pluripolar. -/
theorem IsPluripolar.mono (h : IsPluripolar S) (hs : K ⊆ S) : IsPluripolar K := by
  obtain ⟨ψ, hψ, hy, hp⟩ := h
  exact ⟨ψ, hψ, hy, fun z hz => hp z (hs hz)⟩

/-- A plurisubharmonic function on `E` that is finite at some point is finite almost everywhere. -/
theorem IsPSHOn.ae_ne_bot_univ (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : IsPSHOn ψ univ) (hf : ∃ y, ψ y ≠ ⊥) :
    ∀ᵐ z ∂μ, ψ z ≠ ⊥ := by
  obtain ⟨y, hy⟩ := hf
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hballs : ∀ n : ℕ, ∀ᵐ z ∂μ, z ∈ ball y (2 * ((n : ℝ) + 1)) → ψ z ≠ ⊥ := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨M, hMpos, hM⟩ := h.compact_bound (isCompact_closedBall y (4 * R)) (subset_univ _)
    have hMball : ∀ z ∈ ball y (4 * R), ψ z ≤ M :=
      fun z hz => hM z (ball_subset_closedBall hz)
    have hbig : IsPSHOn ψ (ball y (4 * R)) := h.mono (subset_univ _)
    have hsmall : IsPSHOn ψ (ball y (2 * R)) := h.mono (subset_univ _)
    have hfin := hbig.lintegral_deficit_lt_top (μ := μ) hMball (mem_ball_self hR) hy
    have hae := ae_lt_top (hsmall.measurable_localDeficit isOpen_ball M) (ne_of_lt hfin)
    filter_upwards [hae] with z hz hzin
    intro hpole
    change z ∈ ball y (2 * R) at hzin
    have htop : localDeficit (ball y (2 * R)) M ψ z = ∞ := by
      simp [localDeficit, hzin, deficit, hpole]
    rw [htop] at hz
    exact lt_irrefl _ hz
  have hall : ∀ᵐ z ∂μ, ∀ n : ℕ, z ∈ ball y (2 * ((n : ℝ) + 1)) → ψ z ≠ ⊥ :=
    ae_all_iff.mpr hballs
  filter_upwards [hall] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (dist z y)
  apply hz n
  simp only [mem_ball]
  nlinarith [show (0 : ℝ) ≤ n by positivity]


/-- A pluripolar set has measure zero for every additive Haar measure. -/
theorem IsPluripolar.null (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : IsPluripolar S) : μ S = 0 := by
  obtain ⟨ψ, hψ, hy, hp⟩ := h
  have hnull : μ {z | ψ z = ⊥} = 0 := by
    have hae := hψ.ae_ne_bot_univ μ hy
    simpa only [not_ne_iff] using (ae_iff.mp hae)
  exact measure_mono_null (fun z hz => hp z hz) hnull

end KahlerExtension
