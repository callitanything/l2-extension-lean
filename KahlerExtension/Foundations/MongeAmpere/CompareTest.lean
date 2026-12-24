module

public import KahlerExtension.Foundations.Plane.Cubic
public import KahlerExtension.Foundations.Plane.Stokes

/-!
# A compact comparison test

For the smooth comparison in Proposition 4.1 the difference is
negative on the sphere. Its positive cube on the ball extends by
zero as a function with two derivatives.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {g : E → ℝ} {p : E} {r : ℝ}

/-- Let g be twice continuously differentiable and negative on the sphere of center `p` and radius
`r`. There is a nonnegative twice continuously differentiable function f with compact support in the
open ball that equals max(g, 0)³ on the ball. On the support of f its derivative is a nonnegative
multiple of the derivative of g. -/
theorem comparison_test (hd : ContDiff ℝ 2 g)
    (hneg : ∀ z ∈ sphere p r, g z < 0) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball p r ∧
      (∀ z, 0 ≤ f z) ∧ (∀ z ∈ ball p r, f z = positiveCube (g z)) ∧
      ∀ z ∈ tsupport f, ∃ t : ℝ, 0 ≤ t ∧ fderiv ℝ f z = t • fderiv ℝ g z := by
  let f : E → ℝ := (ball p r).indicator (positiveCube ∘ g)
  have hinside (z : E) (hz : z ∈ ball p r) : f =ᶠ[𝓝 z] positiveCube ∘ g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  have hzero (z : E) (hz : z ∉ ball p r) : f =ᶠ[𝓝 z] (fun _ => 0) := by
    by_cases hc : z ∈ closedBall p r
    · have hs : z ∈ sphere p r := by
        have hle : dist z p ≤ r := hc
        have hn : ¬ dist z p < r := hz
        change dist z p = r
        linarith
      have hh : ∀ᶠ w in 𝓝 z, g w < 0 := hd.continuous.continuousAt.eventually (eventually_lt_nhds (hneg z hs))
      filter_upwards [hh] with w hw
      by_cases hwball : w ∈ ball p r
      · simp [f, hwball, positiveCube, max_eq_right hw.le]
      · simp [f, hwball]
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hc] with w hw
      have hwball : w ∉ ball p r := fun hw' => hw (ball_subset_closedBall hw')
      simp [f, hwball]
  have hf : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball p r
    · exact (positiveCube_contDiff.comp hd).contDiffAt.congr_of_eventuallyEq (hinside z hz)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hzero z hz)
  have hsub : tsupport f ⊆ ball p r := by
    have hsupp : Function.support f ⊆ closedBall p r ∩ {z | 0 ≤ g z} := by
      intro z hz
      have hzball : z ∈ ball p r := by
        by_contra hn
        apply hz
        simp [f, hn]
      refine ⟨ball_subset_closedBall hzball, ?_⟩
      by_contra hn
      have hneg' : g z < 0 := lt_of_not_ge hn
      apply hz
      simp [f, hzball, positiveCube, max_eq_right hneg'.le]
    have hclosed : IsClosed (closedBall p r ∩ {z | 0 ≤ g z}) :=
      isClosed_closedBall.inter (isClosed_le continuous_const hd.continuous)
    have hcl := closure_minimal hsupp hclosed
    intro z hz
    have hz' := hcl hz
    by_contra hn
    have hs : z ∈ sphere p r := by
      have hle : dist z p ≤ r := hz'.1
      have hnot : ¬ dist z p < r := hn
      change dist z p = r
      linarith
    have hnon : 0 ≤ g z := hz'.2
    exact (not_lt_of_ge hnon) (hneg z hs)
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _) (hsub.trans ball_subset_closedBall)
  refine ⟨f, hf, hfc, hsub, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ ball p r
    · simp only [f, indicator_of_mem hz, Function.comp_apply, positiveCube]
      positivity
    · simp [f, hz]
  · intro z hz
    exact indicator_of_mem hz _
  · intro z hz
    let t := 3 * max (g z) 0 ^ 2
    refine ⟨t, by dsimp [t]; positivity, ?_⟩
    have he := (hinside z (hsub hz)).fderiv_eq (𝕜 := ℝ)
    rw [he]
    have hh := (positiveCube_deriv (g z)).hasFDerivAt.comp z
      ((hd.differentiable (by norm_num) z).hasFDerivAt)
    rw [hh.fderiv]
    ext w
    simp [t, smul_eq_mul, mul_comm]

end KahlerExtension
