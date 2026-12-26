module

public import OTConverse.Separation.OneScale.StripSum
public import OTConverse.Separation.OneScale.SmoothPatch

/-!
# Global smooth model at one scale

The model equals the quadratic function near the origin. Smooth patching joins it to a sum
of strip functions outside the central region, preserving nonnegativity of the Levi form.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped BigOperators Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth nonnegative plurisubharmonic function that is quadratic near the origin and,
outside the central region, is supported by a finite collection of barrier strips. -/
theorem exists_barrier_global_model (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδsmall : δ ≤ barrierAlpha n / 2) :
    ∃ b : EuclideanSpace ℂ (Fin n) → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x v, 0 ≤ leviValue b x v) ∧
      (∀ x, ‖x‖ ≤ barrierAlpha n / 8 → b x = 1 + ‖x‖ ^ 2) ∧
      (∀ x, 1 / 2 ≤ ‖x‖ →
        (∀ i : Fin n × Fin 4, δ ≤ |(barrierSigma (barrierCoeff n) (barrierAlpha n) i x).re|) →
        b x = 0) := by
  let E := EuclideanSpace ℂ (Fin n)
  let R := barrierRegion n
  obtain ⟨s, hs, hs0, hslev, hspos, hszero⟩ := exists_barrier_strip_sum n hδ
  have hbpos : ∀ x ∈ frontier R, 0 < s x := by
    intro x hx
    obtain ⟨i, hi⟩ := barrierRegion_frontier_zero hx
    apply hspos
    exact ⟨i, by rw [hi, abs_zero]; exact hδ⟩
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier R, 4 ≤ C * s x := by
    by_cases hne : (frontier R).Nonempty
    · obtain ⟨z, hz, hmin⟩ := (barrierRegion_frontier_compact n).exists_isMinOn hne hs.continuous.continuousOn
      have hsz : 0 < s z := hbpos z hz
      refine ⟨4 / s z, by positivity, ?_⟩
      intro x hx
      have hle := hmin hx
      change s z ≤ s x at hle
      have hrat : 1 ≤ s x / s z := (le_div_iff₀ hsz).2 (by linarith)
      have he : (4 / s z) * s x = 4 * (s x / s z) := by ring
      rw [he]
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim
  obtain ⟨C, hC0, hC⟩ := hC
  let f : E → ℝ := fun x => 1 + ‖x‖ ^ 2
  let g : E → ℝ := fun x => C * s x
  let V : Set E := interior Rᶜ ∪ {x | f x + 1 < g x + (1 - smoothRamp 1)}
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_id.norm_sq ℂ)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hs
  have hV : IsOpen V := isOpen_interior.union
    (isOpen_lt (hf.continuous.add continuous_const) (hg.continuous.add continuous_const))
  have hfg_frontier (x : E) (hx : x ∈ frontier R) : f x + 1 < g x + (1 - smoothRamp 1) := by
    have hxball := barrierRegion_closure_bounded n (frontier_subset_closure hx)
    have hxnorm : ‖x‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hxball
    have hC' := hC x hx
    have hramp := smoothRamp_one_bounds
    dsimp [f, g]
    nlinarith [norm_nonneg x]
  have hcover : Rᶜ ⊆ V := by
    intro x hx
    by_cases hi : x ∈ interior Rᶜ
    · exact Or.inl hi
    · right
      apply hfg_frontier
      rw [frontier_eq_closure_inter_closure]
      constructor
      · have hh : x ∉ (closure R)ᶜ := by simpa [← interior_compl] using hi
        exact not_not.mp hh
      · exact subset_closure hx
  have hdom : ∀ x ∈ R ∩ V, f x + 1 ≤ g x + (1 - smoothRamp 1) := by
    intro x ⟨hxR, hxV⟩
    rcases hxV with hxV | hxV
    · exact ((interior_subset hxV) hxR).elim
    · exact hxV.le
  have hflev (x : E) (_ : x ∈ R) (v : E) : 0 ≤ leviValue f x v := by
    have hn : ContDiff ℝ 2 (fun x : E => ‖x‖ ^ 2) := contDiff_id.norm_sq ℂ
    have he := leviValue_add (p := x)
      (contDiff_const : ContDiff ℝ 2 (fun _ : E => (1 : ℝ))).contDiffAt hn.contDiffAt v
    have he' : leviValue f x v = ‖v‖ ^ 2 := by
      change leviValue (fun x : E => 1 + ‖x‖ ^ 2) x v = _
      rw [he, leviValue_const, zero_add]
      simpa using leviValue_norm_sub_sq (0 : E) x v
    rw [he']
    positivity
  have hglev (x v : E) : 0 ≤ leviValue g x v := by
    change 0 ≤ leviValue (fun x => C * s x) x v
    rw [leviValue_const_mul C (hs.of_le (by simp)).contDiffAt]
    exact mul_nonneg hC0.le (hslev x v)
  obtain ⟨b, hbs, hblev, hbin, hbout, hbeq⟩ :=
    exists_smooth_psh_patch (barrierRegion_open n) hV hcover hf hg hdom hflev hglev
  refine ⟨b, hbs, ?_, hblev, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ R
    · rw [hbin x hx]
      change 0 ≤ f x + smoothRamp (g x + (1 - smoothRamp 1) - f x)
      have hh := smoothRamp_nonneg (g x + (1 - smoothRamp 1) - f x)
      dsimp [f]
      positivity
    · rw [hbout x hx]
      exact mul_nonneg hC0.le (hs0 x)
  · intro x hx
    have hc := barrierCentral_in_region x hx
    have hsz : s x = 0 := hszero x (fun i => hδsmall.trans (hc.2 i))
    apply hbeq x hc.1
    dsimp [f, g]
    rw [hsz, mul_zero, zero_add]
    have hramp := smoothRamp_one_bounds
    nlinarith [sq_nonneg ‖x‖]
  · intro x hx hsx
    have hnot : x ∈ Rᶜ := by
      intro hR
      have hsmall := barrierRegion_closure_bounded n (subset_closure hR)
      have hsmall' : ‖x‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hsmall
      linarith
    rw [hbout x hnot]
    change C * s x = 0
    rw [hszero x hsx, mul_zero]

end OTConverse
