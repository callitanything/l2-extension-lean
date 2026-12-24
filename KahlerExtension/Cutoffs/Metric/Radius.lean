module

public import KahlerExtension.Cutoffs.Metric.Length
public import KahlerExtension.Cutoffs.Metric.Segment
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The intrinsic distance from a point in ambient coordinates

For Lemma 3.1(a) of the manuscript the image of the metric space is the
domain. Values of the distance outside that image will be ignored.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology Metric

namespace KahlerExtension

variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : M → E} {A : E → E →L[ℂ] E}

/-- Distance from p on the image of the embedding e, totalized arbitrarily. -/
def formRadius (e : M → E) (p : M) (z : E) : ℝ :=
  letI : Nonempty M := ⟨p⟩
  dist p (Function.invFun e z)

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- At the image under the injective map e of a point y, the radius function equals the distance
from p to y. -/
theorem formRadius_apply (he : Function.Injective e) (p y : M) :
    formRadius e p (e y) = dist p y := by
  let : Nonempty M := ⟨p⟩
  change dist p (Function.invFun e (e y)) = dist p y
  rw [Function.leftInverse_invFun he y]

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- The radius function is nonnegative at every point of E. -/
theorem formRadius_nonneg (e : M → E) (p : M) (z : E) :
    0 ≤ formRadius e p z := by
  exact dist_nonneg

omit [InnerProductSpace ℂ E] in
/-- If closed balls of M are compact and e is a topological embedding, the sublevels of the
radius function within the image of e are compact. -/
theorem compact_formRadius_sublevel [ProperSpace M]
    (he : IsEmbedding e) (p : M) (R : ℝ) :
    IsCompact (range e ∩ {z | formRadius e p z ≤ R}) := by
  have hset : range e ∩ {z | formRadius e p z ≤ R} = e '' closedBall p R := by
    ext z
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, by simpa [formRadius_apply he.injective, dist_comm] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, by simpa [formRadius_apply he.injective, dist_comm] using hy⟩
  rw [hset]
  exact (isCompact_closedBall p R).image he.continuous

/-- For the path distance of a form continuous on the image of the embedding e, the distance from
p, read on that image, satisfies the segment bound for the quadratic form. -/
theorem IsFormDistance.segmentBound (hd : IsFormDistance e A) (he : IsEmbedding e)
    (hA : ContinuousOn A (range e)) (p : M) :
    HasSegmentBound (range e) (formValue ∘ A) (formRadius e p) := by
  intro x v C hC hseg hq
  obtain ⟨p0, hp0⟩ := hseg 0 ⟨le_rfl, zero_le_one⟩
  let : Nonempty M := ⟨p0⟩
  let γ : ℝ → M := fun t => Function.invFun e (x + t • v)
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, e (γ t) = x + t • v := by
    intro t ht
    exact Function.invFun_eq (hseg t ht)
  have hγ : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    apply he.isInducing.continuousOn_iff.mpr
    apply (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).congr
    intro t ht
    exact heq t ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (e ∘ γ) v (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hh : HasDerivWithinAt (fun s : ℝ => x + s • v) v (Icc 0 1) t := by
      convert ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)).hasDerivWithinAt using 1 <;> simp
      ext s
      rfl
    apply hh.congr_of_mem
    · intro s hs
      exact heq s hs
    · exact ht
  have hlen := hd.dist_le_length (γ := γ) (v := fun _ => v) (by norm_num) hγ continuousOn_const hder
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (2 * formValue (A (e (γ t))) v)) (Icc 0 1) := by
    have ha : ContinuousOn (fun t => A (e (γ t))) (Icc (0 : ℝ) 1) :=
      hA.comp (he.continuous.continuousOn.comp hγ (mapsTo_univ _ _)) (fun t ht => ⟨γ t, rfl⟩)
    have hi : ContinuousOn (fun t => inner ℂ v (A (e (γ t)) v)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.inner (ha.clm_apply continuousOn_const)
    exact (continuousOn_const.mul hi.re).sqrt
  have hbound : (∫ t in (0 : ℝ)..1, Real.sqrt (2 * formValue (A (e (γ t))) v)) ≤ C := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, C := by
        apply intervalIntegral.integral_mono_on (by norm_num) (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hcont) (intervalIntegrable_const)
        intro t ht
        rw [heq t ht]
        exact Real.sqrt_le_left hC |>.2 (hq t ht)
      _ = C := by simp
  have hd' := hlen.trans hbound
  have h0 : e (γ 0) = x := by simpa using heq 0 ⟨le_rfl, zero_le_one⟩
  have h1 : e (γ 1) = x + v := by simpa using heq 1 ⟨zero_le_one, le_rfl⟩
  have hr0 : formRadius e p x = dist p (γ 0) := by rw [← h0, formRadius_apply he.injective]
  have hr1 : formRadius e p (x + v) = dist p (γ 1) := by rw [← h1, formRadius_apply he.injective]
  rw [hr0, hr1]
  have hdist := abs_dist_sub_le (γ 1) (γ 0) p
  have hdist' : |dist p (γ 1) - dist p (γ 0)| ≤ dist (γ 0) (γ 1) := by
    simpa [dist_comm] using hdist
  exact hdist'.trans hd'

end KahlerExtension
