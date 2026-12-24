module

public import KahlerExtension.Foundations.Levi.LeviContinuous

/-!
# Strict positivity on nearby two-planes

Apply compactness to the sphere of coefficient pairs in
Lemma 5.6. Strict positivity also implies independence of every
nearby pair of directions.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : E → ℝ} {p w v : E}

/-- Let u be C² at `p` with positive Levi form at `p` in every direction a w + b v with (a, b) ≠
0. Then one constant c > 0 gives a strict lower bound c |·|² for the Levi form at all points near
`p` and for all pairs near (w, v). The bound is stated for coefficient pairs of norm one, in the
maximum norm of `ℂ × ℂ`. -/
theorem frame_open (hu : ContDiffAt ℝ 2 u p)
    (hs : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 0 < leviValue u p (a • w + b • v)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∃ W : Set (E × E), IsOpen W ∧ (w, v) ∈ W ∧
        ∀ z ∈ U, ∀ f ∈ W, ∀ t ∈ sphere (0 : ℂ × ℂ) 1,
          c * ‖t.1 • f.1 + t.2 • f.2‖ ^ 2 < leviValue u z (t.1 • f.1 + t.2 • f.2) := by
  let K : Set (ℂ × ℂ) := sphere 0 1
  let q0 : ℝ × (E × (E × E)) := (0, p, (w, v))
  let V : (ℝ × (E × (E × E))) × (ℂ × ℂ) → E := fun q => q.2.1 • q.1.2.2.1 + q.2.2 • q.1.2.2.2
  have hV : Continuous V := by dsimp [V]; fun_prop
  have huniform : ∀ᶠ q : ℝ × (E × (E × E)) in 𝓝 q0, ∀ t ∈ K,
      q.1 * ‖V (q, t)‖ ^ 2 < leviValue u q.2.1 (V (q, t)) := by
    apply (isCompact_sphere (0 : ℂ × ℂ) 1).eventually_forall_of_forall_eventually
    intro t ht
    have hne : t.1 ≠ 0 ∨ t.2 ≠ 0 := by
      by_contra hn
      push Not at hn
      have ht' : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp ht
      have he : t = 0 := by ext <;> simp [hn.1, hn.2]
      simp [he] at ht'
    have hL : ContinuousAt (fun q : (ℝ × (E × (E × E))) × (ℂ × ℂ) => leviValue u q.1.2.1 (V q)) (q0, t) := by
      have hpair : ContinuousAt (fun q : (ℝ × (E × (E × E))) × (ℂ × ℂ) => (q.1.2.1, V q)) (q0, t) := by
        exact (continuous_fst.snd.fst.prodMk hV).continuousAt
      have hh := (leviValue_continuousAt hu (t.1 • w + t.2 • v)).comp (x := (q0, t)) hpair
      simpa [q0, V, Function.comp_def] using hh
    have hleft : ContinuousAt (fun q : (ℝ × (E × (E × E))) × (ℂ × ℂ) => q.1.1 * ‖V q‖ ^ 2) (q0, t) := by
      fun_prop
    have hstrict : q0.1 * ‖V (q0, t)‖ ^ 2 < leviValue u q0.2.1 (V (q0, t)) := by
      simpa [q0, V] using hs t.1 t.2 hne
    exact hleft.eventually_lt hL hstrict
  change ∀ᶠ q : ℝ × (E × (E × E)) in 𝓝 (0, (p, (w, v))), ∀ t ∈ K,
      q.1 * ‖V (q, t)‖ ^ 2 < leviValue u q.2.1 (V (q, t)) at huniform
  obtain ⟨C, hC, ZF, hZF, hsub⟩ := mem_nhds_prod_iff.mp huniform
  obtain ⟨Z, hZ, F, hF, hsub'⟩ := mem_nhds_prod_iff.mp hZF
  obtain ⟨r, hr, hrC⟩ := Metric.mem_nhds_iff.mp hC
  obtain ⟨s, hspos, hsZ⟩ := Metric.mem_nhds_iff.mp hZ
  obtain ⟨d, hdpos, hdF⟩ := Metric.mem_nhds_iff.mp hF
  refine ⟨r / 2, by positivity, ball p s, isOpen_ball, mem_ball_self hspos,
    ball (w, v) d, isOpen_ball, mem_ball_self hdpos, ?_⟩
  intro z hz f hf t ht
  have hc : r / 2 ∈ C := hrC (by
    change dist (r / 2) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have hzf : (z, f) ∈ ZF := hsub' ⟨hsZ hz, hdF hf⟩
  have hh := hsub (show (r / 2, (z, f)) ∈ C ×ˢ ZF from ⟨hc, hzf⟩) t ht
  simpa [V] using hh

end KahlerExtension
