module

public import KahlerExtension.Foundations.Pseudoconvex.SublevelApprox
public import KahlerExtension.Foundations.Pseudoconvex.QuadraticTilt
public import KahlerExtension.Foundations.Pseudoconvex.LevelCriterion
public import KahlerExtension.Foundations.Pseudoconvex.Basic

/-!
# A regular strictly pseudoconvex exhaustion

Only continuous plurisubharmonic exhaustion of the given open set is
required in Lemma 2.3. The smaller sets have compact closure there.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E}

/-- Every pseudoconvex set is the union of an increasing sequence of regular strict sublevel sets,
each with closure contained in the next. -/
theorem IsPseudoconvex.regular_exhaustion (hD : IsPseudoconvex D) :
    ∃ V : ℕ → Set E, (∀ n, IsRegularStrictSublevel (V n)) ∧
      (∀ n, closure (V n) ⊆ V (n + 1)) ∧ Monotone V ∧ (⋃ n, V n) = D := by
  obtain ⟨hopen, u, hu, hpsh, hc⟩ := hD
  have hone (n : ℕ) : ∃ V : Set E, IsRegularStrictSublevel V ∧
      {z ∈ D | u z ≤ (n : ℝ)} ⊆ V ∧ closure V ⊆ {z ∈ D | u z ≤ (n : ℝ) + 1} := by
    obtain ⟨f, hf, hlo, hhi, hlev⟩ := smooth_sublevel_separator hopen hpsh hc (n : ℝ)
    obtain ⟨g, hg, hclose, hreg, hglev⟩ := strict_regular_approximation hf (hc ((n : ℝ) + 2)) (by norm_num : (0 : ℝ) < 1 / 4)
    apply regular_sublevel_between hopen hu hc (n : ℝ) hg
    · intro z hz hzle
      have happrox := hclose z ⟨hz, by linarith⟩
      have hh := hlo z hz hzle
      rw [abs_lt] at happrox
      linarith
    · intro z hz hzlo hzhi
      have happrox := hclose z ⟨hz, hzhi⟩
      have hh := hhi z hz hzlo hzhi
      rw [abs_lt] at happrox
      linarith
    · exact hreg
    · intro z hz hzle w hw
      exact hglev z (hlev z hz hzle) w hw
  choose V hV hlow hupp using hone
  have hnext (n : ℕ) : closure (V n) ⊆ V (n + 1) := by
    apply (hupp n).trans
    intro z hz
    apply hlow (n + 1)
    exact ⟨hz.1, by simpa using hz.2⟩
  have hmono : Monotone V := monotone_nat_of_le_succ (fun n => subset_closure.trans (hnext n))
  refine ⟨V, hV, hnext, hmono, ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact (hupp n (subset_closure hn)).1
  · intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (u z)
    exact mem_iUnion.mpr ⟨n, hlow n ⟨hz, hn.le⟩⟩

end KahlerExtension
