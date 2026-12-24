module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences

/-!
# Pointwise compactness for locally Lipschitz families

A sequential form of the normal family argument following Lemma 2.3.
First extract a subsequence on a countable dense set. The common local
Lipschitz bounds give convergence at every point and continuity there.
-/

public section

noncomputable section

open Set TopologicalSpace Topology Filter Metric
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  {D : Set E} {F : ℕ → E → ℂ}

/-- Let Fₙ be complex-valued functions on a separable metric space, bounded at each point of D
and Lipschitz near each point of D with a constant and radius independent of n. Then a
subsequence converges pointwise on D to a function continuous on D. -/
theorem exists_pointwise_subseq
    (hb : ∀ x ∈ D, ∃ M : ℝ, ∀ n, ‖F n x‖ ≤ M)
    (hl : ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0,
      ∀ n, LipschitzOnWith K (F n) (ball x r ∩ D)) :
    ∃ (σ : ℕ → ℕ) (f : E → ℂ), StrictMono σ ∧ ContinuousOn f D ∧
      ∀ x ∈ D, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
  classical
  obtain ⟨T, hTcount, hTdense⟩ := TopologicalSpace.exists_countable_dense D
  let I := {x : D // x ∈ T}
  let : Countable I := hTcount.to_subtype
  let B : I → ℝ := fun i => Classical.choose (hb i.1 i.1.2)
  have hB (i : I) (n : ℕ) : ‖F n i.1‖ ≤ B i := Classical.choose_spec (hb i.1 i.1.2) n
  let Q : Set (I → ℂ) := {g | ∀ i, g i ∈ closedBall (0 : ℂ) (B i)}
  have hQ : IsCompact Q := isCompact_pi_infinite (fun i => isCompact_closedBall 0 (B i))
  let U : ℕ → I → ℂ := fun n i => F n i.1
  have hU : ∀ n, U n ∈ Q := by
    intro n i
    simpa [U, mem_closedBall, dist_zero_right] using hB i n
  obtain ⟨g, hg, σ, hσ, hlim⟩ := hQ.tendsto_subseq hU
  have hpoint (i : I) : Tendsto (fun n => F (σ n) i.1) atTop (𝓝 (g i)) := by
    exact tendsto_pi_nhds.mp hlim i
  have hseq : ∀ x ∈ D, CauchySeq (fun n => F (σ n) x) := by
    intro x hx
    obtain ⟨r, hr, K, hK⟩ := hl x hx
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ : ℝ := min (r / 2) (ε / (4 * ((K : ℝ) + 1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hd : (⟨x, hx⟩ : D) ∈ closure T := hTdense.closure_eq ▸ mem_univ _
    obtain ⟨y, hyT, hxy⟩ := Metric.mem_closure_iff.mp hd δ hδ
    have hyD : (y : E) ∈ D := y.2
    have hydist : dist x (y : E) < δ := hxy
    let i : I := ⟨y, hyT⟩
    have hc := (hpoint i).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hyball : (y : E) ∈ ball x r ∩ D := ⟨by simp only [mem_ball, dist_comm]; dsimp [δ] at hydist; linarith [min_le_left (r / 2) (ε / (4 * ((K : ℝ) + 1)))], hyD⟩
    have hxball : x ∈ ball x r ∩ D := ⟨mem_ball_self hr, hx⟩
    have h1 := (hK (σ m)).dist_le_mul x hxball y hyball
    have h2 := (hK (σ n)).dist_le_mul x hxball y hyball
    have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hsmall : (K : ℝ) * dist x y < ε / 4 := by
      have hdiv : dist x y < ε / (4 * ((K : ℝ) + 1)) := lt_of_lt_of_le hydist (min_le_right _ _)
      have hh := (lt_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).mp hdiv
      nlinarith [dist_nonneg (x := x) (y := (y : E))]
    have ht1 := dist_triangle (F (σ m) x) (F (σ m) y) (F (σ n) x)
    have ht2 := dist_triangle (F (σ m) y) (F (σ n) y) (F (σ n) x)
    have hm' := hN m hm n hn
    dsimp [i] at hm'
    rw [dist_comm (F (σ n) y) (F (σ n) x)] at ht2
    linarith
  choose f hf using fun x : D => cauchySeq_tendsto_of_complete (hseq x x.2)
  let F₀ : E → ℂ := fun x => if hx : x ∈ D then f ⟨x, hx⟩ else 0
  refine ⟨σ, F₀, hσ, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, K, hK⟩ := hl x hx
    have hbnd : ∀ y ∈ ball x r ∩ D, dist (F₀ y) (F₀ x) ≤ (K : ℝ) * dist y x := by
      intro y hy
      simp only [F₀, dite_eq_left hy.2, dite_eq_left hx]
      apply le_of_tendsto_of_tendsto ((hf ⟨y, hy.2⟩).dist (hf ⟨x, hx⟩)) tendsto_const_nhds
      filter_upwards with n
      exact (hK (σ n)).dist_le_mul y hy x ⟨mem_ball_self hr, hx⟩
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    refine ⟨min r (ε / ((K : ℝ) + 1)), by positivity, ?_⟩
    intro y hy hdist
    have hyr : dist y x < r := lt_of_lt_of_le hdist (min_le_left _ _)
    have hyε : dist y x < ε / ((K : ℝ) + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hh := (lt_div_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mp hyε
    have hh' := hbnd y ⟨hyr, hy⟩
    nlinarith [K.coe_nonneg, dist_nonneg (x := y) (y := x)]
  · intro x hx
    simpa [F₀, hx] using hf ⟨x, hx⟩

end KahlerExtension
