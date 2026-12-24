module

public import KahlerExtension.Foundations.Levi.LeviContinuous
public import KahlerExtension.Foundations.Plane.Hessian

/-!
# The good region for a plane test

Each good set in Lemma 6.1 is closed. Its indicator tends to one
on almost all of the part of the plane where we need to control
the energy in Lemma 6.3.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {w : E → ℝ}

/-- The set of points at which the Levi form of w is at least `c` times the squared norm in all
directions. -/
def leviSuperlevel (w : E → ℝ) (c : ℝ) : Set E :=
  {z | ∀ v, c * ‖v‖ ^ 2 ≤ leviValue w z v}

/-- For a twice continuously differentiable function the set `leviSuperlevel` is closed. -/
theorem isClosed_leviSuperlevel (hw : ContDiff ℝ 2 w) (c : ℝ) :
    IsClosed (leviSuperlevel w c) := by
  have hcont (v : E) : Continuous (fun z => leviValue w z v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : E => (x, v)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : E × E => leviValue w q.1 q.2) ∘ (fun x : E => (x, v))) z
    exact ContinuousAt.comp (f := fun x : E => (x, v)) (x := z)
      (leviValue_continuousAt (p := z) hw.contDiffAt v) hp
  have heq : leviSuperlevel w c = ⋂ v : E, {z | c * ‖v‖ ^ 2 ≤ leviValue w z v} := by
    ext z
    simp [leviSuperlevel]
  rw [heq]
  exact isClosed_iInter (fun v => isClosed_le continuous_const (hcont v))

/-- The density `planeLevi` of a function vanishes outside its closed support. -/
theorem planeLevi_vanish {T : E →L[ℂ] E} (a b : E)
    {z : E} (hz : z ∉ tsupport w) : planeLevi T a b w z = 0 := by
  have hder : z ∉ tsupport (fderiv ℝ w) :=
    fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
  have hzero : fderiv ℝ (fderiv ℝ w) z = 0 := fderiv_of_notMem_tsupport ℝ hder
  simp [planeLevi, planeHessian, cyclicValue, hzero]

end KahlerExtension
