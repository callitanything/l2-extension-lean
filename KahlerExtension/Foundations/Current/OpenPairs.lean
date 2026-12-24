module

public import KahlerExtension.Foundations.Current.Closed

/-!
# Recovering the tests from an open set of ordered pairs

Lemma 6.2. The tested function is quadratic in the first argument
and linear in the second. Two finite differences replace the
polynomial identity theorem.
-/

public section

noncomputable section

open Set Metric Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let P(a, b) satisfy the parallelogram identity along real lines in the first argument and be
real linear along real lines in the second. If P vanishes on a nonempty open set of pairs, then it
vanishes identically. -/
theorem vanish_open_pairs {P : E → E → ℝ} {U : Set (E × E)} (ho : IsOpen U)
    (hne : U.Nonempty) (hu : ∀ p ∈ U, P p.1 p.2 = 0)
    (hq : ∀ a b w (s : ℝ), P (a + s • b) w + P (a - s • b) w =
      2 * P a w + 2 * s ^ 2 * P b w)
    (hl : ∀ a b w (s : ℝ), P a (b + s • w) = P a b + s * P a w) :
    ∀ a b, P a b = 0 := by
  intro a b
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  have hfirst : ∀ w, (x, w) ∈ U → P a w = 0 := by
    intro w hxw
    have hp : ∀ᶠ s : ℝ in 𝓝 0, (x + s • a, w) ∈ U := by
      have hc : Continuous (fun s : ℝ => (x + s • a, w)) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa using ho.mem_nhds hxw)
    have hm : ∀ᶠ s : ℝ in 𝓝 0, (x - s • a, w) ∈ U := by
      have hc : Continuous (fun s : ℝ => (x - s • a, w)) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa using ho.mem_nhds hxw)
    have hex : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ (x + s • a, w) ∈ U ∧ (x - s • a, w) ∈ U := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hp,
        eventually_nhdsWithin_of_eventually_nhds hm] with s hs hp hm
      exact ⟨hs, hp, hm⟩
    obtain ⟨s, hs, hplus, hminus⟩ := hex.exists
    have h0 := hu (x, w) hxw
    have h1 := hu (x + s • a, w) hplus
    have h2 := hu (x - s • a, w) hminus
    have he := hq x a w s
    have hprod : s ^ 2 * P a w = 0 := by nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sq_pos_of_pos hs))
  have hsecond : ∀ᶠ t : ℝ in 𝓝 0, (x, y + t • b) ∈ U := by
    have hc : Continuous (fun t : ℝ => (x, y + t • b)) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using ho.mem_nhds hxy)
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ (x, y + t • b) ∈ U := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hsecond] with t ht hmem
    exact ⟨ht, hmem⟩
  obtain ⟨t, ht, htmem⟩ := hex.exists
  have h0 := hfirst y hxy
  have h1 := hfirst (y + t • b) htmem
  have he := hl a y b t
  have hprod : t * P a b = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht)

end KahlerExtension
