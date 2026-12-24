module

public import KahlerExtension.Foundations.Weak.Holomorphic
public import KahlerExtension.OhsawaTakegoshi.Sequence

/-!
# Locally bounded holomorphic families

For Remark 2.4 a common bound on a neighborhood of each point gives
the Lipschitz control needed for sequential compactness.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {F : ℕ → E → ℂ}

/-- Every point of `D` is the center of a ball in `D` on which all functions `F n` are bounded in
modulus by one constant. The ball and the constant do not depend on `n`. -/
def LocallyBoundedFamily (D : Set E) (F : ℕ → E → ℂ) : Prop :=
  ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ D ∧ ∃ M : ℝ, ∀ n, ∀ z ∈ ball x r, ‖F n z‖ ≤ M

/-- A locally bounded sequence of holomorphic functions on D is locally uniformly Lipschitz. Near
each point of D one ball and one Lipschitz constant serve all indices. -/
theorem LocallyBoundedFamily.lipschitz (h : LocallyBoundedFamily D F)
    (hf : ∀ n, DifferentiableOn ℂ (F n) D) :
    ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, ∀ n, LipschitzOnWith K (F n) (ball x r ∩ D) := by
  intro x hx
  obtain ⟨r, hr, hrD, M, hM⟩ := h x hx
  have hM0 : 0 ≤ M := (norm_nonneg (F 0 x)).trans (hM 0 x (mem_ball_self hr))
  let K : ℝ≥0 := ⟨2 * M / (r / 2), by positivity⟩
  refine ⟨r / 4, by positivity, K, ?_⟩
  intro n
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  simp only [mem_inter_iff, mem_ball] at ha hb
  have ha' : a ∈ ball x r := by
    simp only [mem_ball]
    linarith [ha.1]
  have hsub : ball a (r / 2) ⊆ D := by
    intro z hz
    apply hrD
    have ht := dist_triangle z a x
    simp only [mem_ball] at hz ⊢
    linarith [ha.1]
  have hmaps : MapsTo (F n) (ball a (r / 2)) (closedBall (F n a) (2 * M)) := by
    intro z hz
    have hz' : z ∈ ball x r := by
      have ht := dist_triangle z a x
      simp only [mem_ball] at hz ⊢
      linarith [ha.1]
    have ht := dist_triangle (F n z) (0 : ℂ) (F n a)
    have hzM := hM n z hz'
    have haM := hM n a ha'
    simp only [mem_closedBall, dist_zero_right, dist_zero_left] at ht ⊢
    linarith
  have hb' : b ∈ ball a (r / 2) := by
    have ht := dist_triangle b x a
    simp only [mem_ball]
    rw [dist_comm x a] at ht
    linarith [ha.1, hb.1]
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hf n).mono hsub) hmaps hb'
  change dist (F n a) (F n b) ≤ (2 * M / (r / 2)) * dist a b
  simpa only [dist_comm] using he

/-- A locally bounded sequence of holomorphic functions on D has a subsequence converging
pointwise on D to a function continuous on D. -/
theorem LocallyBoundedFamily.subseq [SecondCountableTopology E]
    (h : LocallyBoundedFamily D F) (hf : ∀ n, DifferentiableOn ℂ (F n) D) :
    ∃ (σ : ℕ → ℕ) (f : E → ℂ), StrictMono σ ∧ ContinuousOn f D ∧
      ∀ x ∈ D, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
  apply exists_pointwise_subseq
  · intro x hx
    obtain ⟨r, hr, _, M, hM⟩ := h x hx
    exact ⟨M, fun n => hM n x (mem_ball_self hr)⟩
  · exact h.lipschitz hf

omit [NormedSpace ℂ E] in
/-- A locally bounded family is uniformly bounded on every compact subset of D, with one bound
for all indices. -/
theorem LocallyBoundedFamily.on_compact (h : LocallyBoundedFamily D F)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M := by
  classical
  have hh (x : K) := h x (hKD x.2)
  choose r hr hrD M hM using hh
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (r x))
    (fun _ => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  let N : K → ℝ≥0 := fun x => ⟨|M x|, abs_nonneg _⟩
  refine ⟨((t.sup N : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_⟩
  intro n z hz
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hz)
  have hbound := hM x n z hzx
  have hsup : N x ≤ t.sup N := Finset.le_sup hxt
  have hsup' : (N x : ℝ) ≤ ((t.sup N : ℝ≥0) : ℝ) := by exact_mod_cast hsup
  exact hbound.trans ((le_abs_self (M x)).trans hsup')

end KahlerExtension
