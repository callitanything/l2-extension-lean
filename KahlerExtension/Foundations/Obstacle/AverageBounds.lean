module

public import KahlerExtension.Foundations.Obstacle.EnvelopeGradient
public import KahlerExtension.Foundations.MongeAmpere.FrameDensity

/-!
# Uniform Levi and mass bounds

The smoothing scale drops out of the upper bounds. They hold
on the whole plane in the proof of Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {d C : ℝ} {k : E → ℝ}

/-- Let `u ≥ 0` be continuous and plurisubharmonic on the whole space with centered second
differences bounded above with constant `C > 0`. Then at every point and for every scale `d > 0`
the Levi form of the average of `u` lies between `0` and `C ‖v‖²`, and its Monge–Ampère density
`planeMongeAmpere` on any two unit vectors lies in `[0, 16 C²]`. The bounds do not depend on
`d`. -/
theorem dilatedAverage_bounds
    (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u)
    (hk : IsAverageKernel (complexVolume E) 1 k) (hd : 0 < d) (x : E) :
    (∀ v, 0 ≤ leviValue (dilatedAverage (complexVolume E) k d u) x v ∧
      leviValue (dilatedAverage (complexVolume E) k d u) x v ≤ C * ‖v‖ ^ 2) ∧
    ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 →
      planeMongeAmpere (dilatedAverage (complexVolume E) k d u) a b x ∈ Icc 0 (16 * C ^ 2) := by
  let f := dilatedAverage (complexVolume E) k d u
  have hs : ContDiff ℝ ∞ f := dilatedAverage_contDiff hu hk hd
  have hl : ∀ v, 0 ≤ leviValue f x v := (dilatedAverage_lower hu hp h0 hk hd x).2
  have hdif := (h.dilated hu hk d).second_le hs x
  have hb (v : E) : leviValue f x v ≤ C * ‖v‖ ^ 2 := by
    have hh := hdif (Complex.I • v)
    rw [norm_smul, Complex.norm_I, one_mul] at hh
    unfold leviValue
    linarith [hdif v]
  refine ⟨fun v => ⟨hl v, hb v⟩, ?_⟩
  intro a b ha hbn
  have he := (smoothLeviField_spec hs).2.2.1 x
  constructor
  · apply planeHessian_nonneg
    · intro v
      rw [he]
      exact hl v
    · intro v
      have h' := hl v
      dsimp only [leviValue, secondReal] at h'
      linarith
  · rw [planeMongeAmpere_eq_frameSquare hs]
    refine (frameSquare_le _ _ _).trans ?_
    rw [he, he]
    have ha' : leviValue f x a ≤ C := by simpa [ha] using hb a
    have hb' : leviValue f x b ≤ C := by simpa [hbn] using hb b
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (by gcongr) hb' (hl b) (by positivity)

end KahlerExtension
