module

public import OTConverse.Separation.Iteration.Compensated
public import KahlerExtension.Foundations.Plurisubharmonic.Local

/-!
# A locally stationary compensated limit

Off the intersection of the closed stage sets, every point has a neighborhood on which all
sufficiently late partial sums agree. This gives smoothness of the limit without estimating
a series of derivatives.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- If all later increments vanish off a stage set, all later partial sums there agree. -/
theorem compensatedPartial_stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (F : ℕ → Set E)
    (htail : ∀ j x, x ∉ F j → ∀ k, j < k → g k x = 0)
    (j : ℕ) (x : E) (hx : x ∉ F j) :
    ∀ k, j ≤ k → compensatedPartial g k x = compensatedPartial g j x := by
  intro k hk
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
  | succ k ih =>
    by_cases hkj : k < j
    · have : k + 1 = j := by omega
      rw [this]
    · have hjk : j ≤ k := by omega
      have hg0 := htail j x hx (k + 1) (by omega)
      change compensatedPartial g k x + leviCompensator (compensatedPartial g k) * g (k + 1) x = _
      rw [hg0, mul_zero, add_zero, ih hjk]

/-- The pointwise limit of compensated partial sums. Outside the exceptional intersection
it is eventually constant. -/
def compensatedLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (x : E) : ℝ :=
  atTop.limUnder (fun j => compensatedPartial g j x)

/-- Off a stage set the pointwise limit is that stage's partial sum. -/
theorem compensatedLimit_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (F : ℕ → Set E)
    (htail : ∀ j x, x ∉ F j → ∀ k, j < k → g k x = 0)
    (j : ℕ) (x : E) (hx : x ∉ F j) :
    compensatedLimit g x = compensatedPartial g j x := by
  have he : (fun k => compensatedPartial g k x) =ᶠ[atTop]
      (fun _ => compensatedPartial g j x) := by
    exact eventually_atTop.mpr ⟨j, fun k hk => compensatedPartial_stationary g F htail j x hx k hk⟩
  have ht : Tendsto (fun k => compensatedPartial g k x) atTop
      (𝓝 (compensatedPartial g j x)) := tendsto_const_nhds.congr' he.symm
  exact ht.limUnder_eq

/-- If the later increments vanish off closed stage sets and the current partial sum is
plurisubharmonic there, the limit is smooth and plurisubharmonic outside their intersection. -/
theorem compensatedLimit_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → E → ℝ) (F T : ℕ → Set E) (hF : ∀ j, IsClosed (F j))
    (hTF : ∀ j, T j ⊆ F j) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j))
    (htail : ∀ j x, x ∉ F j → ∀ k, j < k → g k x = 0)
    (haway : ∀ j x, x ∉ T j → ∀ v, 0 ≤ leviValue (g j) x v)
    (hcover : ∀ j x, x ∈ T j → x ∉ T (j + 1) →
      ∀ v, ‖v‖ ^ 2 ≤ leviValue (g (j + 1)) x v) :
    let A : Set E := ⋂ j, F j
    ContDiffOn ℝ ∞ (compensatedLimit g) Aᶜ ∧
      IsPSHOn (fun x => (compensatedLimit g x : EReal)) Aᶜ := by
  let A : Set E := ⋂ j, F j
  have hopen : IsOpen Aᶜ := (isClosed_iInter hF).isOpen_compl
  have hex (x : E) (hx : x ∈ Aᶜ) : ∃ j, x ∉ F j := by
    simpa only [A, mem_compl_iff, mem_iInter, not_forall] using hx
  have hlev := compensatedPartial_levi g T hg hc haway hcover
  constructor
  · intro x hx
    obtain ⟨j, hj⟩ := hex x hx
    have he : compensatedLimit g =ᶠ[𝓝 x] compensatedPartial g j := by
      filter_upwards [(hF j).isOpen_compl.mem_nhds hj] with y hy
      exact compensatedLimit_eq g F htail j y hy
    exact (((compensatedPartial_regular g hg hc j).1.contDiffAt).congr_of_eventuallyEq he).contDiffWithinAt
  · apply IsPSHOn.of_local hopen
    intro x hx
    obtain ⟨j, hj⟩ := hex x hx
    refine ⟨(F j)ᶜ, (hF j).isOpen_compl, hj, ?_⟩
    have hs : ContDiff ℝ 2 (compensatedPartial g j) :=
      (compensatedPartial_regular g hg hc j).1.of_le (by simp)
    apply (isPSHOn_of_levi (U := (F j)ᶜ) hs (fun y hy v => hlev j y (fun h => hy (hTF j h)) v)).congr
    intro y hy
    exact congrArg (fun t : ℝ => (t : EReal)) (compensatedLimit_eq g F htail j y hy).symm

end OTConverse
