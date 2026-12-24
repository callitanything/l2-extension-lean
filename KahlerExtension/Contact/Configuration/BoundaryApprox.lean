module

public import Mathlib.Analysis.Fourier.AddCircle
public import KahlerExtension.Foundations.Plurisubharmonic.DiscMean

/-!
# Approximation on the boundary of the unit disc

For Lemma 5.6 only the entire extension of a trigonometric
polynomial's real part is used. The circle is equipped with its
normalized Haar measure, as in the submean inequality.
-/

public section

noncomputable section

open Set MeasureTheory Metric Topology
open scoped ComplexConjugate

namespace KahlerExtension

private theorem fourier_nat_pow (n : ℕ) (x : AddCircle (1 : ℝ)) :
    AddCircle.fourier (n : ℤ) x = ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) x : Circle) : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, AddCircle.fourier_add, AddCircle.fourier_one, ih, pow_succ]
    simp [AddCircle.homeomorphCircle_apply]

/-- Every continuous real function on the unit circle is uniformly approximated, within any ε > 0,
by the real part of an entire function. -/
theorem circle_approx_real_entire (b : Circle → ℝ) (hb : Continuous b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ a : Circle, |(g (a : ℂ)).re - b a| < ε := by
  let H := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let B : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => (b (H x) : ℂ), Complex.continuous_ofReal.comp (hb.comp H.continuous)⟩
  have hc : B ∈ closure (↑(Submodule.span ℂ (Set.range (AddCircle.fourier (T := (1 : ℝ))))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨F, hF, hdist⟩ := Metric.mem_closure_iff.mp hc ε hε
  have hrepr : ∀ c : ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ x : AddCircle (1 : ℝ), (g (H x : ℂ)).re = (c * F x).re := by
    clear hdist hc
    induction hF using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      intro c
      cases n with
      | ofNat n =>
        refine ⟨fun z => c * z ^ n, by fun_prop, ?_⟩
        intro x
        change (c * (H x : ℂ) ^ n).re = (c * AddCircle.fourier (n : ℤ) x).re
        rw [fourier_nat_pow]
      | negSucc n =>
        refine ⟨fun z => starRingEnd ℂ c * z ^ (n + 1), by fun_prop, ?_⟩
        intro x
        have hn : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        rw [hn, AddCircle.fourier_neg, fourier_nat_pow]
        change ((starRingEnd ℂ) c * (H x : ℂ) ^ (n + 1)).re =
          (c * (starRingEnd ℂ) ((H x : ℂ) ^ (n + 1))).re
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
    | zero =>
      intro c
      exact ⟨fun _ => 0, by fun_prop, by simp⟩
    | add f g hf hg ihf ihg =>
      intro c
      obtain ⟨p, hp, hpe⟩ := ihf c
      obtain ⟨q, hq, hqe⟩ := ihg c
      refine ⟨fun z => p z + q z, hp.add hq, ?_⟩
      intro x
      simp only [add_apply, mul_add, Complex.add_re]
      rw [hpe, hqe]
    | smul d f hf ih =>
      intro c
      obtain ⟨p, hp, hpe⟩ := ih (c * d)
      refine ⟨p, hp, ?_⟩
      intro x
      simpa [mul_assoc] using hpe x
  obtain ⟨g, hg, hge⟩ := hrepr 1
  refine ⟨g, hg, ?_⟩
  intro a
  let x := H.symm a
  have hx : H x = a := H.apply_symm_apply a
  have h := (ContinuousMap.dist_apply_le_dist (f := B) (g := F) x).trans_lt hdist
  have hre : |(F x).re - b a| ≤ ‖F x - B x‖ := by
    have hh := Complex.abs_re_le_norm (F x - B x)
    simpa [B, hx] using hh
  have hnorm : ‖F x - B x‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using h
  have hgx := hge x
  simp only [one_mul] at hgx
  have hga : (g (a : ℂ)).re = (F x).re := by simpa [hx] using hgx
  rw [hga]
  exact lt_of_le_of_lt hre hnorm

/-- If a continuous real function b on the unit circle has mean less than c, then some entire
function g satisfies b < Re g on the circle and Re g(0) < c. The mean is taken with respect to the
normalized Haar measure `circleLaw`. -/
theorem circle_majorant (b : Circle → ℝ) (hb : Continuous b)
    {c : ℝ} (hc : (∫ a : Circle, b a ∂circleLaw) < c) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ a : Circle, b a < (g (a : ℂ)).re) ∧ (g 0).re < c := by
  let δ : ℝ := (c - ∫ a : Circle, b a ∂circleLaw) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨p, hp, happ⟩ := circle_approx_real_entire b hb hδ
  let g : ℂ → ℂ := fun z => p z + (δ : ℂ)
  have hg : Differentiable ℂ g := hp.add (differentiable_const _)
  have hpc : Continuous (fun a : Circle => p (a : ℂ)) := hp.continuous.comp continuous_subtypeVal
  have hpi : Integrable (fun a : Circle => p (a : ℂ)) circleLaw :=
    hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbint : Integrable b circleLaw := hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpr : Integrable (fun a : Circle => (p (a : ℂ)).re) circleLaw := hpi.re
  have hbound : (∫ a : Circle, (p (a : ℂ)).re ∂circleLaw) ≤ (∫ a : Circle, b a ∂circleLaw) + δ := by
    calc
      _ ≤ ∫ a : Circle, (b a + δ) ∂circleLaw := by
        apply integral_mono hpr (hbint.add (integrable_const δ))
        intro a
        change (p (a : ℂ)).re ≤ b a + δ
        have h := (abs_lt.mp (happ a)).2
        linarith
      _ = _ := by rw [integral_add hbint (integrable_const δ)]; simp
  have hmean := circleLaw_holomorphic_mean hp.differentiableOn
  have hre : (∫ a : Circle, (p (a : ℂ)).re ∂circleLaw) = (p 0).re := by
    have hh := Complex.reCLM.integral_comp_comm hpi
    rw [hmean] at hh
    simpa using hh
  refine ⟨g, hg, ?_, ?_⟩
  · intro a
    have h := (abs_lt.mp (happ a)).1
    change b a < (p (a : ℂ) + (δ : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  · change (p 0 + (δ : ℂ)).re < c
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [hre] at hbound
    dsimp [δ] at *
    linarith

end KahlerExtension
