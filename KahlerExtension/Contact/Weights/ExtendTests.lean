module

public import KahlerExtension.Cutoffs.DirichletIntegral.WeakBall
public import KahlerExtension.Foundations.Averages.Representative
public import KahlerExtension.Contact.Weights.Untruncate
public import KahlerExtension.Cutoffs.DirichletIntegral.Anchor
public import KahlerExtension.Contact.Weights.CommonDual
public import KahlerExtension.Ambient.ExtendsPSH

/-!
# All weights extend on the same neighborhood

Lemma 6.3 from the common plane tests of Lemma 6.1 and the argument of
Lemma 3.4(b). The segment and radii are fixed before choosing any weight
or truncation level.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U V W D : Set E} {p : E} {χ : ℕ → E → ℝ}

/-- Let `D ⊆ U` be open sets such that plurisubharmonic functions extend from `D` to `U`, and let
the tests of Lemma 6.1 be available on a bounded neighborhood `W` of a point `p` of the closure of
`D`. Suppose that `D` has null complement in an open neighborhood of `p` inside `W`, with a
sequence of cutoffs whose energy there tends to zero. Then `p` has one neighborhood `V` such that
every plurisubharmonic function on `D` extends from `V ∩ D` to `V`. -/
theorem HasCommonPlaneTests.extend_weights (ht : HasCommonPlaneTests D W U)
    (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U) (he : ExtendsPSH D U)
    (hW : W ∈ 𝓝 p) (hb : Bornology.IsBounded W)
    (hp : p ∈ closure D)
    (hV : IsOpen V) (hpV : p ∈ V) (hs : V ⊆ W)
    (hn : complexVolume E (V \ D) = 0) (hχ : IsEnergyCutoffSequence D V χ) :
    ∃ V ∈ 𝓝 p, ∀ φ : E → EReal, IsPSHOn φ D →
      ∃ ψ : E → EReal, IsPSHOn ψ V ∧ EqOn ψ φ (V ∩ D) := by
  have hVW : V ∩ W ∈ 𝓝 p := inter_mem (hV.mem_nhds hpV) hW
  obtain ⟨y, r, hr, hyD, hpVWball, hpathVW⟩ := anchor_segment hD hp hVW
  have hpVball : closedBall p r ⊆ V := hpVWball.trans inter_subset_left
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • (p - y)) r ⊆ V :=
    fun t ht => (hpathVW t ht).trans inter_subset_left
  let R : ℝ := r / 8
  let V' : Set E := ball p R
  have hR : 0 < R := by dsimp [R]; positivity
  have hV'sub : V' ⊆ V := by
    apply (ball_subset_closedBall.trans (closedBall_subset_closedBall _)).trans hpVball
    dsimp [R]
    linarith
  have hn' : complexVolume E (V' \ D) = 0 := by
    apply measure_mono_null (show V' \ D ⊆ V \ D from fun z hz => ⟨hV'sub hz.1, hz.2⟩) hn
  refine ⟨V', isOpen_ball.mem_nhds (mem_ball_self hR), ?_⟩
  intro φ hφ
  obtain ⟨φU, hφU, hφeq⟩ := he φ hφ
  have he' : ∀ u : E → ℝ, Measurable u → (∀ z, 0 ≤ u z) →
      IsPSHOn (fun z => (u z : EReal)) U →
      ∃ ψ : E → EReal, IsPSHOn ψ V' ∧ EqOn ψ (fun z => (u z : EReal)) (V' ∩ D) := by
    intro u hum hu0 hu
    have hdualW := ht.dual_bounds hU hu (fun z _ => hu0 z) hDU hb
    have hdual : ∀ v, HasDualBound (V ∩ D) u v :=
      fun v => (hdualW v).mono (inter_subset_inter_left D hs)
    have hweak := weak_ball hD hV (hb.subset hs) hχ hr hyD hpVball hpath hum hu0
      (hu.mono hDU) hdual
    have heq : 4 * R = r / 2 := by dsimp [R]; ring
    have hint : IntegrableOn u (ball p (4 * R)) (complexVolume E) := by
      rw [heq]
      exact hweak.1
    have hwl : HasWeakLevi (ball p (4 * R)) u := by
      rw [heq]
      exact hweak.2
    exact hwl.representative hR hint hum hu0 hD (hu.mono hDU)
  obtain ⟨ψ, hψ, hψeq⟩ := extend_of_nonnegative (μ := complexVolume E) hU hDU
    isOpen_ball hn' he' φU hφU
  refine ⟨ψ, hψ, ?_⟩
  intro z hz
  exact (hψeq hz).trans (hφeq hz.2)

end KahlerExtension
