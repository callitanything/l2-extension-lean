module

public import KahlerExtension.Contact.Configuration.HartogsContour
public import KahlerExtension.Ambient.Division

/-!
# Exclusion of a point by holomorphic division

A division identity at a single point already rules out that
point on every interior disc of the family in the variant of Lemma 5.6 with exterior
division.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : Set E} {y : E} {S : Set ℂ} {Φ : ℂ → ℂ → E}

/-- Let `G` have a division identity at `y`, and let Φ(w, ·), for w in a connected open set `S`
that contains 0, be a family of discs that depends holomorphically on w. Suppose that the boundary
circles lie in `G` for every w ∈ `S`, and that for w near 0 the closed discs are holomorphic and
lie in `G`. Then no disc of the family passes through `y` at an interior point. For w away from 0
the discs need not lie in `G`. -/
theorem HasDivisionAt.avoid (h : HasDivisionAt G y) (hS : IsOpen S)
    (hconn : IsPreconnected S) (h0 : 0 ∈ S)
    (hc : ContinuousOn (Function.uncurry Φ) (S ×ˢ sphere (0 : ℂ) 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableOn ℂ (fun w => Φ w z) S)
    (hb : ∀ w ∈ S, MapsTo (Φ w) (sphere (0 : ℂ) 1) G)
    (hs : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableOn ℂ (Φ w) (closedBall 0 1) ∧
      MapsTo (Φ w) (closedBall 0 1) G) :
    ∀ w ∈ S, ∀ τ ∈ ball (0 : ℂ) 1, Φ w τ ≠ y := by
  classical
  obtain ⟨m, L, a, ha, hid⟩ := h
  intro w hw τ hτ
  have hτc : τ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hτ
  let F : ℂ → ℂ → ℂ := fun s z => ∑ j, L j (Φ s τ - y) * a j (Φ s z)
  have hcontτ : ContinuousOn (fun s => Φ s τ) S := (hd τ hτc).continuousOn
  have hFcont : ContinuousOn (Function.uncurry F) (S ×ˢ sphere (0 : ℂ) 1) := by
    apply continuousOn_finsetSum
    intro j hj
    have hτprod : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 τ) (S ×ˢ sphere (0 : ℂ) 1) :=
      hcontτ.comp continuousOn_fst (fun p hp => hp.1)
    have hfirst : ContinuousOn (fun p : ℂ × ℂ => L j (Φ p.1 τ - y))
        (S ×ˢ sphere (0 : ℂ) 1) :=
      (L j).continuous.continuousOn.comp
        (hτprod.sub continuousOn_const)
        (mapsTo_univ _ _)
    have hsecond : ContinuousOn (fun p : ℂ × ℂ => a j (Φ p.1 p.2))
        (S ×ˢ sphere (0 : ℂ) 1) :=
      (ha j).continuousOn.comp hc (fun p hp => hb p.1 hp.1 hp.2)
    exact hfirst.mul hsecond
  have hFdiff : ∀ z ∈ sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun s => F s z) S := by
    intro z hz
    apply DifferentiableOn.fun_sum
    intro j hj
    have hfirst : DifferentiableOn ℂ (fun s => L j (Φ s τ - y)) S :=
      (L j).differentiable.comp_differentiableOn ((hd τ hτc).sub (differentiableOn_const y))
    have hsecond : DifferentiableOn ℂ (fun s => a j (Φ s z)) S :=
      (ha j).comp (hd z (sphere_subset_closedBall hz)) (fun s hs => hb s hs hz)
    exact hfirst.mul hsecond
  have hFsmall : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableOn ℂ (F s) (closedBall 0 1) ∧ F s τ = 1 := by
    filter_upwards [hs] with s ⟨hsdiff, hsmap⟩
    constructor
    · apply DifferentiableOn.fun_sum
      intro j hj
      exact ((ha j).comp hsdiff hsmap).const_mul _
    · exact hid (Φ s τ) (hsmap hτc)
  obtain ⟨z, hz, hn⟩ := hartogs_contour hS hconn h0 hτ hFcont hFdiff hFsmall w hw
  intro he
  apply hn
  simp [F, he]

end KahlerExtension
