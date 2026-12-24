module

public import KahlerExtension.Foundations.Plurisubharmonic.SeriesLimit
public import KahlerExtension.Foundations.Pluripolar.PoleSeries
public import KahlerExtension.Foundations.Pluripolar.NormalizeSeries
public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Countable unions of pluripolar sets

Choose a point outside the union of the given pole loci.
A normalized series remains finite there and equals minus
infinity on every prescribed set, as required in Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S K : Set E}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The empty set is pluripolar. -/
theorem isPluripolar_empty : IsPluripolar (∅ : Set E) := by
  refine ⟨fun _ => 0, isPSHOn_const 0 (by simp) univ, ⟨0, by simp⟩, ?_⟩
  simp

/-- A countable union of pluripolar sets is pluripolar. No measurability or closedness is
assumed. -/
theorem isPluripolar_iUnion {A : ℕ → Set E} (h : ∀ n, IsPluripolar (A n)) :
    IsPluripolar (⋃ n, A n) := by
  choose ψ hψ hfinite hp using h
  have hne : ∀ᵐ y ∂complexVolume E, ∀ n, ψ n y ≠ ⊥ := by
    apply ae_all_iff.mpr
    intro n
    exact (hψ n).ae_ne_bot_univ (complexVolume E) (hfinite n)
  obtain ⟨y, hy⟩ := hne.exists
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hnorm (n : ℕ) : ∃ g : E → EReal, IsPSHOn g univ ∧
      (∀ z ∈ closedBall (0 : E) (n : ℝ), g z ≤ 0) ∧
      ((-((1 / 2 : ℝ) ^ n) : ℝ) : EReal) ≤ g y ∧
      (∀ z, ψ n z = ⊥ → g z = ⊥) :=
    (hψ n).normalize_summand (hy n) (isCompact_closedBall _ _) (by positivity)
  choose g hg hgn hgy hgp using hnorm
  have hballs (n : ℕ) (z : E) (hz : z ∈ ball (0 : E) (n : ℝ)) : g n z ≤ 0 :=
    hgn n z (ball_subset_closedBall hz)
  obtain ⟨φ, hφ, hlim⟩ := isPSHOn_series_limit hg hballs
  refine ⟨φ, hφ, ?_, ?_⟩
  · refine ⟨y, ?_⟩
    have hlower : ((-2 : ℝ) : EReal) ≤ φ y := by
      apply ge_of_tendsto (hlim y)
      exact Filter.Eventually.of_forall (pole_series_lower_bound hgy)
    intro hbot
    rw [hbot] at hlower
    simp at hlower
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    have hbot : g n z = ⊥ := hgp n z (hp n z hn)
    have hev := pole_series_at_pole hbot
    have ht : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, g i z) atTop (𝓝 (⊥ : EReal)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      exact hn.symm
    exact tendsto_nhds_unique (hlim z) ht

/-- The union of two pluripolar sets is pluripolar. -/
theorem IsPluripolar.union (h : IsPluripolar S) (h' : IsPluripolar K) :
    IsPluripolar (S ∪ K) := by
  let A : ℕ → Set E := fun n => if n = 0 then S else K
  have hA (n : ℕ) : IsPluripolar (A n) := by
    by_cases hn : n = 0 <;> simp [A, hn, h, h']
  apply (isPluripolar_iUnion hA).mono
  intro z hz
  rcases hz with hz | hz
  · exact mem_iUnion.mpr ⟨0, by simpa [A] using hz⟩
  · exact mem_iUnion.mpr ⟨1, by simpa [A] using hz⟩

end KahlerExtension
