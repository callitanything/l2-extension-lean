module

public import KahlerExtension.Foundations.Current.CompactMass
public import KahlerExtension.Foundations.Current.TestIntegrable
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH
public import KahlerExtension.Foundations.Plurisubharmonic.Comparison
public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Potentials.LocalPotential
public import KahlerExtension.Foundations.Averages.SlideInf
public import KahlerExtension.Foundations.Averages.SmoothAverages
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Potentials of the zero extension on balls

For Theorem 1.2(b). On every convex open set $U$ inside the ambient set, the extension by
zero of a closed nonnegative form is the distributional Levi form of a plurisubharmonic
function, which is smooth on $U\cap D$.

* A partition of unity glues the local potentials up to a smooth closed form on $U$. Their
  differences are smooth by Weyl's lemma, and one more application of
  `exists_smooth_levi_potential`, on all of $U$, removes this form.
* The plurisubharmonic representative is the infimum over $M$ of the representatives of the
  truncations $\max(w,-M)$. Each of these comes from `slide_inf`, applied to the nonnegative
  function $\max(w,-M)+M$.

The complex dimension is at least two; see `KahlerExtension.Foundations.Potentials.Newton`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff Distributions

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

section Glue

variable {D V U : Set E} {A : E → E →L[ℂ] E}

/-- The diagonal coefficients of the zero extension are locally integrable. -/
theorem HasLocalCoefficients.diagonal (h : HasLocalCoefficients (complexVolume E) D U A)
    (hD : IsOpen D) (v : E) :
    LocallyIntegrableOn (D.indicator fun z => formValue (A z) v) U (complexVolume E) := by
  intro x hx
  obtain ⟨W, hW, hxW, hi⟩ := h x hx
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), ?_⟩
  have h1 : IntegrableOn (fun z => formValue (A z) v) (W ∩ D) (complexVolume E) := by
    have he : (fun z => formValue (A z) v) =
        fun z => (1 / 2 : ℝ) * realTwoForm (A z) v (Complex.I • v) := by
      funext z
      rw [realTwoForm_j]
      ring
    rw [he]
    exact (hi v (Complex.I • v)).const_mul (1 / 2 : ℝ)
  rw [IntegrableOn, integrable_indicator_iff hD.measurableSet, IntegrableOn,
    Measure.restrict_restrict hD.measurableSet, inter_comm]
  exact h1

/-- The defining identity of a weak potential is local. -/
theorem isWeakPotential_of_local (hD : IsOpen D) (hU : IsOpen U)
    (hco : HasLocalCoefficients (complexVolume E) D U A) {w : E → ℝ}
    (hl : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ IsWeakPotential D W A w) :
    IsWeakPotential D U A w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hw : LocallyIntegrableOn w U (complexVolume E) := by
    intro x hx
    obtain ⟨W, hW, hxW, h⟩ := hl x hx
    have h1 := h.1 x hxW
    rw [hW.nhdsWithin_eq hxW] at h1
    exact h1.filter_mono nhdsWithin_le_nhds
  refine ⟨hw, ?_⟩
  intro g hg hgc hgs v
  let Ω : TopologicalSpace.Opens E := ⟨U, hU⟩
  have hr (g : E → ℝ) : (∫ z in D, g z * formValue (A z) v ∂complexVolume E) =
      ∫ z, D.indicator (fun z => formValue (A z) v) z * g z ∂complexVolume E := by
    rw [← integral_indicator hD.measurableSet]
    congr 1
    funext z
    by_cases hz : z ∈ D <;> simp [hz, mul_comm]
  have hφ (φ : 𝓓(Ω, ℝ)) : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  have hi1 (φ : 𝓓(Ω, ℝ)) := integrable_mul_levi hw ((hφ φ).of_le (by simp))
    φ.hasCompactSupport φ.tsupport_subset v
  have hi2 (φ : 𝓓(Ω, ℝ)) := integrable_mul_test (hco.diagonal hD v) (hφ φ).continuous
    φ.hasCompactSupport φ.tsupport_subset
  let T : 𝓓(Ω, ℝ) →+ ℝ :=
    { toFun := fun φ => (∫ z, w z * leviValue φ z v ∂complexVolume E) -
        ∫ z, D.indicator (fun z => formValue (A z) v) z * φ z ∂complexVolume E
      map_zero' := by
        have h0 (z : E) : leviValue (0 : E → ℝ) z v = 0 := leviValue_const 0 z v
        simp [h0]
      map_add' := by
        intro φ ψ
        have h1 (z : E) : leviValue (⇑(φ + ψ)) z v = leviValue φ z v + leviValue ψ z v :=
          leviValue_add (((hφ φ).of_le (by simp)).contDiffAt)
            (((hφ ψ).of_le (by simp)).contDiffAt) v
        have h2 (z : E) : (φ + ψ) z = φ z + ψ z := rfl
        simp only [h1, h2, mul_add]
        rw [integral_add (hi1 φ) (hi1 ψ), integral_add (hi2 φ) (hi2 ψ)]
        ring }
  have hT : T = 0 := by
    apply AddMonoidHom.eq_zero_of_locally_vanishing
    intro x hx
    obtain ⟨W, hW, hxW, h⟩ := hl x hx
    refine ⟨W, hW, hxW, fun φ hφW => ?_⟩
    have h1 := h.2 φ (hφ φ) φ.hasCompactSupport hφW v
    rw [hr] at h1
    exact sub_eq_zero.2 h1
  have h2 := DFunLike.congr_fun hT (⟨g, hg, hgc, hgs⟩ : 𝓓(Ω, ℝ))
  rw [hr]
  exact sub_eq_zero.1 h2

/-- A weak potential on `U` is a weak potential on every subset `V` of `U`. -/
theorem IsWeakPotential.mono {w : E → ℝ} (h : IsWeakPotential D U A w) (hV : V ⊆ U) :
    IsWeakPotential D V A w :=
  ⟨h.1.mono_set hV, fun g hg hc hs v => h.2 g hg hc (hs.trans hV) v⟩

/-- A function that agrees almost everywhere on the open set `U` with a weak potential on `U` is a
weak potential of the same form on `U`. -/
theorem IsWeakPotential.congr_ae {w w' : E → ℝ} (h : IsWeakPotential D U A w)
    (hU : IsOpen U) (he : w =ᵐ[(complexVolume E).restrict U] w') : IsWeakPotential D U A w' := by
  refine ⟨h.1.congr he, fun g hg hc hs v => ?_⟩
  rw [← h.2 g hg hc hs v]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 he] with z hz
  by_cases hzU : z ∈ U
  · rw [hz hzU]
  · rw [leviValue_eq_zero_of_notMem (fun hh => hzU (hs hh)), mul_zero, mul_zero]

/-- Two weak potentials of the same form differ, almost everywhere, by a smooth pluriharmonic
function. -/
theorem IsWeakPotential.exists_sub {w w' : E → ℝ} (h : IsWeakPotential D U A w)
    (h' : IsWeakPotential D U A w') (hU : IsOpen U) :
    ∃ H : E → ℝ, ContDiffOn ℝ ∞ H U ∧
      (fun z => w z - w' z) =ᵐ[(complexVolume E).restrict U] H ∧
      ∀ z ∈ U, ∀ v, leviValue H z v = 0 := by
  apply exists_pluriharmonic_representative hU (h.1.sub h'.1)
  intro g hg hc hs v
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_mul_levi h.1 (hg.of_le (by simp)) hc hs v)
    (integrable_mul_levi h'.1 (hg.of_le (by simp)) hc hs v), h.2 g hg hc hs v,
    h'.2 g hg hc hs v, sub_self]

/-- Adding a smooth function with vanishing Levi form. -/
theorem IsWeakPotential.add_smooth {w H : E → ℝ} (h : IsWeakPotential D U A w)
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) (h0 : ∀ z ∈ U, ∀ v, leviValue H z v = 0) :
    IsWeakPotential D U A (fun z => w z + H z) := by
  have hHl : LocallyIntegrableOn H U (complexVolume E) :=
    hH.continuousOn.locallyIntegrableOn hU.measurableSet
  refine ⟨h.1.add hHl, fun g hg hc hs v => ?_⟩
  simp only [add_mul]
  rw [integral_add (integrable_mul_levi h.1 (hg.of_le (by simp)) hc hs v)
    (integrable_mul_levi hHl (hg.of_le (by simp)) hc hs v), h.2 g hg hc hs v,
    integral_levi_parts_on hU hH (hg.of_le (by simp)) hc hs v]
  have : (fun z => g z * leviValue H z v) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ tsupport g
    · rw [h0 z (hs hz) v, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  rw [this, integral_zero, add_zero]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff times a function smooth on the open set carrying the cutoff. -/
theorem contDiffOn_cutoff_mul {η H : E → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ V)
    (hU : IsOpen U) (hV : IsOpen V) (hH : ContDiffOn ℝ ∞ H (U ∩ V)) :
    ContDiffOn ℝ ∞ (fun z => η z * H z) U := by
  intro x hx
  by_cases hxV : x ∈ V
  · exact ((hη.contDiffAt).mul
      (hH.contDiffAt ((hU.inter hV).mem_nhds ⟨hx, hxV⟩))).contDiffWithinAt
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h => hxV (hs h))] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Levi operator vanishes when the Levi form does. -/
theorem levi_operator_eq_zero (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℂ] E))
    (hL : ∀ (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E),
      (inner ℂ ((L H) v) w).re = (H v w + H (Complex.I • v) (Complex.I • w)) / 4)
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, H v w = H w v)
    (h0 : ∀ v, H v v + H (Complex.I • v) (Complex.I • v) = 0) : L H = 0 := by
  ext v
  have hw (w : E) : (inner ℂ ((L H) v) w).re = 0 := by
    rw [hL]
    have h1 := h0 (v + w)
    simp only [smul_add, map_add, add_apply] at h1
    have h2 := h0 v
    have h3 := h0 w
    have h4 := hs w v
    have h5 := hs (Complex.I • w) (Complex.I • v)
    linarith
  have h1 := hw ((L H) v)
  have h2 : (inner ℂ ((L H) v) ((L H) v)).re = ‖(L H) v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2] at h1
  simpa using h1

omit [MeasurableSpace E] [BorelSpace E] in
/-- Local smooth functions on a cover with pluriharmonic differences have the same Levi form
as one smooth function on a convex open set. -/
theorem exists_smooth_levi_gluing (hU : IsOpen U) (hconv : Convex ℝ U) {W : ℕ → Set E}
    (hW : ∀ i, IsOpen (W i)) (hWU : ∀ x ∈ U, ∃ i, x ∈ W i) {S : ℕ → E → ℝ}
    (hS : ∀ i, ContDiffOn ℝ ∞ (S i) (W i))
    (hSS : ∀ i k, ∃ H : E → ℝ, ContDiffOn ℝ ∞ H (W i ∩ W k) ∧
      EqOn (fun z => S i z - S k z) H (W i ∩ W k) ∧
      ∀ z ∈ W i ∩ W k, ∀ v, leviValue H z v = 0) :
    ∃ h : E → ℝ, ContDiffOn ℝ ∞ h U ∧
      ∀ i, ∀ z ∈ U ∩ W i, ∀ v, leviValue h z v = leviValue (S i) z v := by
  classical
  obtain ⟨L, hL⟩ := exists_levi_operator E
  let Q : (E → ℝ) → E → E →L[ℂ] E := fun f z => L (fderiv ℝ (fderiv ℝ f) z)
  have hQc {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) : Q f z = Q g z := by
    simp only [Q]
    rw [h.fderiv.fderiv_eq]
  have hQf (f : E → ℝ) (z v : E) : formValue (Q f z) v = leviValue f z v := by
    have hh := hL (fderiv ℝ (fderiv ℝ f) z) v v
    simp only [formValue, leviValue, secondReal, Q]
    rw [← hh]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hQik (i k : ℕ) {z : E} (hz : z ∈ W i ∩ W k) : Q (S i) z = Q (S k) z := by
    obtain ⟨H, hH, hHe, hH0⟩ := hSS i k
    have hn := ((hW i).inter (hW k)).mem_nhds hz
    have hHz : ContDiffAt ℝ 2 H z := (hH.contDiffAt hn).of_le (by simp)
    have hSz : ContDiffAt ℝ 2 (S k) z :=
      ((hS k).contDiffAt ((hW k).mem_nhds hz.2)).of_le (by simp)
    have h1 : S i =ᶠ[𝓝 z] S k + H := by
      filter_upwards [hn] with y hy
      have := hHe hy
      simp only [Pi.add_apply] at this ⊢
      linarith
    have h2 : fderiv ℝ (fderiv ℝ (S k + H)) z =
        fderiv ℝ (fderiv ℝ (S k)) z + fderiv ℝ (fderiv ℝ H) z := by
      have h3 : fderiv ℝ (S k + H) =ᶠ[𝓝 z] fderiv ℝ (S k) + fderiv ℝ H := by
        filter_upwards [hHz.eventually (by simp), hSz.eventually (by simp)] with y h4 h5
        exact fderiv_add (h5.differentiableAt (by norm_num)) (h4.differentiableAt (by norm_num))
      rw [h3.fderiv_eq]
      exact fderiv_add ((hSz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        ((hHz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have h3 : L (fderiv ℝ (fderiv ℝ H) z) = 0 := by
      apply levi_operator_eq_zero L hL
      · exact fun v w => (hHz.isSymmSndFDerivAt (by simp)).eq v w
      · intro v
        have := hH0 z hz v
        simp only [leviValue, secondReal] at this
        linarith
    rw [hQc h1]
    simp only [Q]
    rw [h2, map_add, h3, add_zero]
  let ix : E → ℕ := fun z => if h : ∃ i, z ∈ W i then h.choose else 0
  have hix {z : E} (hz : z ∈ U) : z ∈ W (ix z) := by
    have h := hWU z hz
    simp only [ix, dite_eq_left h]
    exact h.choose_spec
  let R : E → E →L[ℂ] E := fun z => Q (S (ix z)) z
  have hR (i : ℕ) {z : E} (hz : z ∈ U ∩ W i) : R z = Q (S i) z :=
    hQik _ _ ⟨hix hz.1, hz.2⟩
  have hloc : ∀ z ∈ U, ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ R =ᶠ[𝓝 z] Q F := by
    intro z hz
    obtain ⟨i, hi⟩ := hWU z hz
    obtain ⟨F, hF, h⟩ := exists_smooth_global (hW i) (hS i) isCompact_singleton
      (singleton_subset_iff.2 hi)
    refine ⟨F, hF, ?_⟩
    filter_upwards [(h z rfl).eventuallyEq_nhds, hU.mem_nhds hz, (hW i).mem_nhds hi]
      with y h1 h2 h3
    rw [hR i ⟨h2, h3⟩]
    exact (hQc h1).symm
  have hRs : ContDiffOn ℝ ∞ R U := by
    intro z hz
    obtain ⟨F, hF, h⟩ := hloc z hz
    exact ((levi_field L hL hF).1.contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt
  have hRc : IsClassicallyClosed U R := by
    intro z hz v w t
    obtain ⟨F, hF, h⟩ := hloc z hz
    have h1 := isClassicallyClosed_of_levi hF (levi_field L hL hF).2.2 univ z (mem_univ z) v w t
    have h2 (a b : E) : (fun y => realTwoForm (R y) a b) =ᶠ[𝓝 z]
        fun y => realTwoForm (Q F y) a b := h.mono fun y hy => by simp only [hy]
    rw [(h2 w t).fderiv_eq, (h2 t v).fderiv_eq, (h2 v w).fderiv_eq]
    exact h1
  obtain ⟨h, hh, hhR⟩ := exists_smooth_levi_potential hU hconv hRs hRc
  refine ⟨h, hh, fun i z hz v => ?_⟩
  rw [hhR z hz.1, hR i hz, hQf]

/-- Local weak potentials on a convex open set give one weak potential. -/
theorem exists_weak_potential (hD : IsOpen D) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hco : HasLocalCoefficients (complexVolume E) D U A)
    (hl : ∀ x ∈ U, ∃ R : ℝ, 0 < R ∧ ∃ u : E → ℝ, IsWeakPotential D (ball x R) A u) :
    ∃ w : E → ℝ, IsWeakPotential D U A w := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, isWeakPotential_of_local hD hU hco (by simp)⟩
  choose! R hR u hu using hl
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := fun x => ball x (R x / 2))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos (hR x hx))))
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  obtain ⟨p, rfl⟩ := htc.exists_eq_range htne
  have hp (i : ℕ) : p i ∈ U := htU ⟨i, rfl⟩
  let V : ℕ → Set E := fun i => ball (p i) (R (p i))
  let W : ℕ → Set E := fun i => ball (p i) (R (p i) / 2)
  have hVo (i : ℕ) : IsOpen (V i) := isOpen_ball
  have hWo (i : ℕ) : IsOpen (W i) := isOpen_ball
  have hWV (i : ℕ) : W i ⊆ V i := ball_subset_ball (half_le_self (hR _ (hp i)).le)
  have hWU : ∀ x ∈ U, ∃ i, x ∈ W i := by
    intro x hx
    obtain ⟨y, ⟨i, rfl⟩, hy⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨i, hy⟩
  -- a partition of unity whose partial sums are eventually one
  let χ (i : ℕ) : ContDiffBump (p i) :=
    ⟨R (p i) / 2, 3 * R (p i) / 4, half_pos (hR _ (hp i)), by linarith [hR _ (hp i)]⟩
  have hχ1 (i : ℕ) {z : E} (hz : z ∈ W i) : χ i z = 1 :=
    (χ i).one_of_mem_closedBall (ball_subset_closedBall hz)
  have hχs (i : ℕ) : tsupport (χ i) ⊆ V i := by
    rw [(χ i).tsupport_eq]
    exact closedBall_subset_ball (by
      change 3 * R (p i) / 4 < R (p i)
      linarith [hR _ (hp i)])
  let η : ℕ → E → ℝ := fun i z => χ i z * ∏ j ∈ Finset.range i, (1 - χ j z)
  have hη (i : ℕ) : ContDiff ℝ ∞ (η i) :=
    (χ i).contDiff.mul (contDiff_prod fun j _ => contDiff_const.sub (χ j).contDiff)
  have hηs (i : ℕ) : tsupport (η i) ⊆ V i := tsupport_mul_subset_left.trans (hχs i)
  have hsum (n : ℕ) (z : E) :
      ∑ i ∈ Finset.range n, η i z = 1 - ∏ j ∈ Finset.range n, (1 - χ j z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
      simp only [η]
      ring
  have hη0 {i j : ℕ} {z : E} (hz : z ∈ W i) (hj : j ∉ Finset.range (i + 1)) : η j z = 0 := by
    have hij : i ∈ Finset.range j := by simp at hj ⊢; omega
    simp only [η]
    rw [Finset.prod_eq_zero hij (by rw [hχ1 i hz, sub_self]), mul_zero]
  have hη1 {i : ℕ} {z : E} (hz : z ∈ W i) : ∑ j ∈ Finset.range (i + 1), η j z = 1 := by
    rw [hsum, Finset.prod_eq_zero (Finset.self_mem_range_succ i) (by rw [hχ1 i hz, sub_self]),
      sub_zero]
  let w : E → ℝ := fun z => ∑' j, η j z * u (p j) z
  have hw {i : ℕ} {z : E} (hz : z ∈ W i) :
      w z = ∑ j ∈ Finset.range (i + 1), η j z * u (p j) z :=
    tsum_eq_sum fun j hj => by rw [hη0 hz hj, zero_mul]
  -- the smooth differences of the local potentials
  choose H hH hHe hH0 using fun i j => ((hu (p i) (hp i)).mono
    (inter_subset_left (t := V j))).exists_sub ((hu (p j) (hp j)).mono
      (inter_subset_right (s := V i))) ((hVo i).inter (hVo j))
  let S : ℕ → E → ℝ := fun i z => ∑ j ∈ Finset.range (i + 1), η j z * H i j z
  have hS (i : ℕ) : ContDiffOn ℝ ∞ (S i) (W i) := by
    apply ContDiffOn.sum
    intro j _
    exact (contDiffOn_cutoff_mul (hη j) (hηs j) (hVo i) (hVo j) (hH i j)).mono (hWV i)
  have hSw (i : ℕ) : (fun z => u (p i) z - w z) =ᵐ[(complexVolume E).restrict (W i)] S i := by
    have h1 : ∀ᵐ z ∂complexVolume E, ∀ j, z ∈ V i ∩ V j →
        u (p i) z - u (p j) z = H i j z :=
      ae_all_iff.2 fun j =>
        (ae_restrict_iff' ((hVo i).inter (hVo j)).measurableSet).1 (hHe i j)
    rw [EventuallyEq, ae_restrict_iff' (hWo i).measurableSet]
    filter_upwards [h1] with z hz hzW
    have h2 : u (p i) z = ∑ j ∈ Finset.range (i + 1), η j z * u (p i) z := by
      rw [← Finset.sum_mul, hη1 hzW, one_mul]
    rw [hw hzW, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub]
    by_cases hj : z ∈ V j
    · rw [hz j ⟨hWV i hzW, hj⟩]
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hj (hηs j hh)), zero_mul, zero_mul]
  have hSS (i k : ℕ) : ∃ H : E → ℝ, ContDiffOn ℝ ∞ H (W i ∩ W k) ∧
      EqOn (fun z => S i z - S k z) H (W i ∩ W k) ∧
      ∀ z ∈ W i ∩ W k, ∀ v, leviValue H z v = 0 := by
    have hsub : W i ∩ W k ⊆ V i ∩ V k := inter_subset_inter (hWV i) (hWV k)
    have ho : IsOpen (W i ∩ W k) := (hWo i).inter (hWo k)
    refine ⟨H i k, (hH i k).mono hsub, ?_, fun z hz => hH0 i k z (hsub hz)⟩
    apply Measure.eqOn_open_of_ae_eq (μ := complexVolume E) _ ho
      (((hS i).mono inter_subset_left).sub ((hS k).mono inter_subset_right)).continuousOn
      ((hH i k).mono hsub).continuousOn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hSw i),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hSw k),
      ae_restrict_of_ae_restrict_of_subset hsub (hHe i k)] with z h1 h2 h3
    rw [← h1, ← h2, ← h3]
    ring
  obtain ⟨h, hh, hhS⟩ := exists_smooth_levi_gluing hU hconv hWo hWU hS hSS
  refine ⟨fun z => w z + h z, isWeakPotential_of_local hD hU hco ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hWU x hx
  have ho : IsOpen (U ∩ W i) := hU.inter (hWo i)
  refine ⟨U ∩ W i, ho, ⟨hx, hi⟩, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fun z => h z - S i z) (U ∩ W i) :=
    (hh.mono inter_subset_left).sub ((hS i).mono inter_subset_right)
  have h2 := ((hu (p i) (hp i)).mono (inter_subset_right.trans (hWV i) :
    U ∩ W i ⊆ V i)).add_smooth ho h1 (fun z hz v => by
      have hz1 : ContDiffAt ℝ 2 h z := ((hh.contDiffAt (hU.mem_nhds hz.1))).of_le (by simp)
      have hz2 : ContDiffAt ℝ 2 (S i) z :=
        (((hS i).contDiffAt ((hWo i).mem_nhds hz.2))).of_le (by simp)
      have h3 := leviValue_add hz1 (contDiffAt_const.mul hz2 :
        ContDiffAt ℝ 2 (fun y => (-1 : ℝ) * S i y) z) v
      have h4 := leviValue_const_mul (-1) hz2 v
      have h5 : (fun z => h z - S i z) = fun z => h z + (-1 : ℝ) * S i z := by
        funext y
        ring
      rw [h5, h3, h4, hhS i z hz]
      ring)
  apply h2.congr_ae ho
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (hSw i)] with z hz
  rw [← hz]
  ring

end Glue

section Representative

variable {D V U : Set E} {A : E → E →L[ℂ] E} {f : E → ℝ}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding a real constant to a plurisubharmonic function on `U` gives a plurisubharmonic function
on `U`. -/
theorem IsPSHOn.add_real {φ : E → EReal} (h : IsPSHOn φ U) (c : ℝ) :
    IsPSHOn (fun z => φ z + (c : EReal)) U :=
  h.add (isPSHOn_const (c : EReal) (EReal.coe_lt_top c) U)

/-- A plurisubharmonic representative of a weak potential on a smaller ball. The averages of
the potential and their truncations from below are plurisubharmonic, so the truncations of the
potential have nonnegative distributional Levi form and `slide_inf` applies to them. -/
theorem IsWeakPotential.exists_local_psh {w : E → ℝ} {p : E} {R : ℝ}
    (h : IsWeakPotential D (ball p (10 * R)) A w) (hR : 0 < R)
    (hD : IsOpen D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v) :
    ∃ ψ : E → EReal, IsPSHOn ψ (ball p (2 * R)) ∧
      ψ =ᵐ[(complexVolume E).restrict (ball p (2 * R))] fun z => (w z : EReal) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let μ : Measure E := complexVolume E
  let a : E → ℝ := (closedBall p (9 * R)).indicator w
  have hsub9 : closedBall p (9 * R) ⊆ ball p (10 * R) := closedBall_subset_ball (by linarith)
  have ha : Integrable a μ :=
    (h.1.integrableOn_compact_subset hsub9 (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  obtain ⟨ρ, K, hρ, hK⟩ := kernel_family μ hR
  have hKa (n : ℕ) : IsAverageKernel μ (ρ n) (K n) := (hK n).2
  let s : ℕ → E → ℝ := fun n => slide μ a (K n)
  have hs (n : ℕ) : ContDiff ℝ ∞ (s n) :=
    slide_contDiff ha.locallyIntegrable (hKa n).2.1 (hKa n).2.2.1
  have hsi (n : ℕ) : Integrable (s n) μ := ((hKa n).mass ha).1
  have hspsh (n : ℕ) : IsPSHOn (fun z => (s n z : EReal)) (ball p (8 * R)) := by
    apply isPSHOn_of_levi ((hs n).of_le (by simp))
    intro x hx v
    obtain ⟨hρ0, hkC, hkc, hks, hk0, -, -⟩ := hKa n
    let g : E → ℝ := fun z => K n (x - z)
    have hg : ContDiff ℝ ∞ g := hkC.comp (contDiff_const.sub contDiff_id)
    have hgc : HasCompactSupport g := hkc.comp_homeomorph (Homeomorph.subLeft x)
    have hgs : tsupport g ⊆ closedBall p (9 * R) := by
      intro z hz
      have h1 := hks (tsupport_comp_subset_preimage (K n)
        (continuous_const.sub continuous_id) hz)
      have h2 : dist x z ≤ ρ n := by simpa [dist_eq_norm] using h1
      have h3 := (hK n).1
      have h4 : dist x p < 8 * R := hx
      have h5 := dist_triangle_left z p x
      rw [mem_closedBall]
      linarith
    change 0 ≤ leviValue (slide μ a (K n)) x v
    rw [slide_levi ha.locallyIntegrable hkC hkc]
    have h1 : slide μ a (fun z => leviValue (K n) z v) x = ∫ z, w z * leviValue g z v ∂μ := by
      unfold slide
      congr 1
      funext z
      rw [show leviValue g z v = leviValue (K n) (x - z) v from leviValue_reflect hkC x z v]
      by_cases hz : z ∈ closedBall p (9 * R)
      · rw [show a z = w z from indicator_of_mem hz w]
      · dsimp only
        rw [← leviValue_reflect hkC x z v,
          leviValue_eq_zero_of_notMem (g := fun y => K n (x - y)) (fun hh => hz (hgs hh)),
          mul_zero, mul_zero]
    rw [h1, h.2 g hg hgc (hgs.trans hsub9) v]
    exact setIntegral_nonneg hD.measurableSet fun z hz => mul_nonneg (hk0 _) (hp z hz v)
  let c : ℕ → E → ℝ := fun M z => max (a z) (-(M : ℝ))
  have hcut {x : ℝ} (M : ℕ) : |max x (-(M : ℝ))| ≤ |x| := by
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rcases le_total x (-(M : ℝ)) with hx | hx
    · rw [max_eq_right hx, abs_neg, abs_of_nonneg hM, abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx]
  have hci {u : E → ℝ} (hu : Integrable u μ) (M : ℕ) :
      Integrable (fun z => max (u z) (-(M : ℝ))) μ := by
    refine hu.mono (hu.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    exact Eventually.of_forall fun z => hcut M
  have hweak (M : ℕ) : HasWeakLevi (ball p (8 * R)) (fun z => c M z + M) := by
    intro g hg hgc hgs hg0 v
    obtain ⟨C, hC⟩ := (continuous_leviValue hg v).bounded_above_of_compact_support
      (hasCompactSupport_leviValue hgc v)
    have hsplit {u : E → ℝ} (hu : Integrable u μ) :
        (∫ z, (max (u z) (-(M : ℝ)) + M) * leviValue g z v ∂μ) =
          (∫ z, max (u z) (-(M : ℝ)) * leviValue g z v ∂μ) + ∫ z, M * leviValue g z v ∂μ := by
      simp only [add_mul]
      apply integral_add
      · exact (hci hu M).mul_bdd (continuous_leviValue hg v).aestronglyMeasurable
          (Eventually.of_forall hC)
      · exact ((continuous_leviValue hg v).integrable_of_hasCompactSupport
          (hasCompactSupport_leviValue hgc v)).const_mul _
    have hlim : Tendsto (fun n => ∫ z, max (s n z) (-(M : ℝ)) * leviValue g z v ∂μ) atTop
        (𝓝 (∫ z, c M z * leviValue g z v ∂μ)) := by
      apply tendsto_integral_mul_of_abs (fun n => hci (hsi n) M) (hci ha M)
        (continuous_leviValue hg v).aestronglyMeasurable hC
      refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_)
        (tendsto_integral_abs_slide_sub hρ hKa ha)
      apply integral_mono ((hci (hsi n) M).sub (hci ha M)).abs ((hsi n).sub ha).abs
      intro z
      exact abs_max_sub_max_le_abs _ _ _
    have hlim2 := hlim.add_const (∫ z, M * leviValue g z v ∂μ)
    rw [← hsplit ha] at hlim2
    apply ge_of_tendsto hlim2
    refine Eventually.of_forall fun n => ?_
    rw [← hsplit (hsi n)]
    have hpsh : IsPSHOn (fun z => ((max (s n z) (-(M : ℝ)) + M : ℝ) : EReal))
        (ball p (8 * R)) := by
      apply (((hspsh n).sup (isPSHOn_const ((-(M : ℝ) : ℝ) : EReal)
        (EReal.coe_lt_top _) _)).add_real M).congr
      intro z _
      simp only [Pi.sup_apply, EReal.coe_add, EReal.coe_strictMono.monotone.map_max]
    exact weak_levi_of_nonnegative isOpen_ball hpsh
      (fun z _ => by linarith [le_max_right (s n z) (-(M : ℝ))]) g hg hgc hgs hg0 v
  have hcl (M : ℕ) : LocallyIntegrable (fun z => c M z + M) μ :=
    (hci ha M).locallyIntegrable.add (locallyIntegrable_const _)
  have hK2 (n : ℕ) : ρ n ≤ 2 * R ∧ IsAverageKernel μ (ρ n) (K n) :=
    ⟨(hK n).1.trans (by linarith), hKa n⟩
  have hinf (M : ℕ) := slide_inf (p := p) (hcl M)
    (fun z => by
      have := le_max_right (a z) (-(M : ℝ))
      change 0 ≤ max (a z) (-(M : ℝ)) + M
      linarith) hK2
    (HasWeakLevi.smooth_averages (R := 2 * R)
      (by simpa only [show 4 * (2 * R) = 8 * R by ring] using hweak M) (hcl M) hK2) hρ
  let φ : ℕ → E → EReal := fun M z =>
    (⨅ n, (slide μ (fun z => c M z + M) (K n) z : EReal)) + ((-(M : ℝ) : ℝ) : EReal)
  have hφ (M : ℕ) : IsPSHOn (φ M) (ball p (2 * R)) := (hinf M).1.add_real _
  have hφae (M : ℕ) : ∀ᵐ z ∂μ, z ∈ ball p (2 * R) → φ M z = (c M z : EReal) := by
    have hL := tendsto_integral_abs_slide_sub hρ hKa (hci ha M)
    have hL' : Tendsto (fun n => eLpNorm (slide μ (c M) (K n) - c M) 1 μ) atTop (𝓝 0) := by
      have h1 (n : ℕ) : eLpNorm (slide μ (c M) (K n) - c M) 1 μ =
          ENNReal.ofReal (∫ z, |slide μ (c M) (K n) z - c M z| ∂μ) := by
        have hi : Integrable (slide μ (c M) (K n) - c M) μ :=
          ((hKa n).mass (hci ha M)).1.sub (hci ha M)
        rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hi]
        rfl
      simp only [h1]
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp hL
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL'
    obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
    filter_upwards [hae] with z hz hzb
    have h1 := ((hinf M).2 z hzb).comp hns.tendsto_atTop
    have h2 : Tendsto (fun i => (slide μ (fun z => c M z + M) (K (ns i)) z : EReal)) atTop
        (𝓝 ((c M z + M : ℝ) : EReal)) := by
      apply continuous_coe_real_ereal.continuousAt.tendsto.comp
      have h3 (i : ℕ) : slide μ (fun z => c M z + M) (K (ns i)) z =
          slide μ (c M) (K (ns i)) z + M := by
        rw [slide_add (hKa _) (hci ha M).locallyIntegrable (locallyIntegrable_const _),
          slide_const (hKa _)]
      simp only [h3]
      exact hz.add_const _
    have h4 := tendsto_nhds_unique h1 h2
    simp only [φ]
    rw [h4, ← EReal.coe_add]
    congr 1
    ring
  have hmono : ∀ z ∈ ball p (2 * R), Antitone fun M => φ M z := by
    intro z hz M N hMN
    apply (hφ N).le_of_ae_le (μ := μ) isOpen_ball (hφ M).1 _ z hz
    rw [EventuallyLE, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hφae M, hφae N] with y h1 h2 hy
    rw [h1 hy, h2 hy, EReal.coe_le_coe_iff]
    exact max_le_max le_rfl (neg_le_neg (by exact_mod_cast hMN))
  refine ⟨fun z => ⨅ M, φ M z, isPSHOn_iInf hφ hmono, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_all_iff.2 hφae] with z hz hzb
  have haw : a z = w z := indicator_of_mem
    (ball_subset_closedBall (ball_subset_ball (by linarith) hzb)) w
  rw [← haw]
  simp only [hz _ hzb]
  apply le_antisymm
  · obtain ⟨M, hM⟩ := exists_nat_ge (-(a z))
    refine (iInf_le _ M).trans ?_
    rw [EReal.coe_le_coe_iff]
    exact max_le le_rfl (by linarith)
  · exact le_iInf fun M => EReal.coe_le_coe_iff.2 (le_max_left _ _)

/-- An almost everywhere statement on an open set follows from local ones. -/
theorem ae_restrict_of_local {μ : Measure E} (hU : IsOpen U) {P : E → Prop}
    (hl : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ᵐ z ∂μ.restrict W, P z) :
    ∀ᵐ z ∂μ.restrict U, P z := by
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨hxU, -⟩ := Classical.not_imp.1 hx
  obtain ⟨W, hW, hxW, h⟩ := hl x hxU
  refine ⟨_ ∩ W, inter_mem_nhdsWithin _ (hW.mem_nhds hxW), ?_⟩
  rw [ae_restrict_iff' hW.measurableSet, ae_iff] at h
  refine measure_mono_null (fun y hy => ?_) h
  exact Classical.not_imp.2 ⟨hy.2, (Classical.not_imp.1 hy.1).2⟩

/-- A weak potential of a nonnegative form has a plurisubharmonic representative. -/
theorem IsWeakPotential.exists_psh {w : E → ℝ} (h : IsWeakPotential D U A w)
    (hU : IsOpen U) (hD : IsOpen D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v) :
    ∃ ψ : E → EReal, IsPSHOn ψ U ∧
      ψ =ᵐ[(complexVolume E).restrict U] fun z => (w z : EReal) := by
  have hl : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ φ : E → EReal, IsPSHOn φ (ball x r) ∧
      φ =ᵐ[(complexVolume E).restrict (ball x r)] fun z => (w z : EReal) := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨2 * (ε / 10), by positivity, ?_⟩
    apply (h.mono (V := ball x (10 * (ε / 10))) ?_).exists_local_psh (by positivity) hD hp
    rwa [mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0)]
  choose! r hr φ hφ hae using hl
  have heq : ∀ x ∈ U, EqOn (φ x) (fun z => φ z z) (ball x (r x) ∩ U) := by
    intro x hx y hy
    have ho : IsOpen (ball x (r x) ∩ ball y (r y)) := isOpen_ball.inter isOpen_ball
    refine ((hφ x hx).mono inter_subset_left).eqOn_of_ae_eq (μ := complexVolume E) ho
      ((hφ y hy.2).mono inter_subset_right) ?_ ⟨hy.1, mem_ball_self (hr y hy.2)⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x hx),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae y hy.2)] with z h1 h2
    rw [h1, h2]
  refine ⟨fun z => φ z z, IsPSHOn.of_local hU fun x hx => ?_,
    ae_restrict_of_local hU fun x hx => ?_⟩
  · exact ⟨ball x (r x) ∩ U, isOpen_ball.inter hU, ⟨mem_ball_self (hr x hx), hx⟩,
      ((hφ x hx).mono inter_subset_left).congr (heq x hx)⟩
  · refine ⟨ball x (r x) ∩ U, isOpen_ball.inter hU, ⟨mem_ball_self (hr x hx), hx⟩, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x hx),
      ae_restrict_mem (isOpen_ball.inter hU).measurableSet] with z h1 h2
    exact (heq x hx h2).symm.trans h1

/-- Smooth potentials on the original domain are weak potentials. -/
theorem isWeakPotential_of_smooth (hV : IsOpen V) (hVD : V ⊆ D) (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f V) (h : ∀ z ∈ V, ∀ v, leviValue f z v = formValue (A z) v) :
    IsWeakPotential D V A f := by
  refine ⟨hf.continuousOn.locallyIntegrableOn hV.measurableSet, fun g hg hc hs v => ?_⟩
  rw [integral_levi_parts_on hV hf (hg.of_le (by simp)) hc hs v,
    ← integral_indicator hD.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ tsupport g
  · rw [indicator_of_mem (hVD (hs hz)), h z (hs hz)]
  · have h0 := image_eq_zero_of_notMem_tsupport hz
    by_cases hzD : z ∈ D <;> simp [h0, hzD]

end Representative

section Main

/-- The extended-real function `ψ` is a potential on `U`, in the sense of distributions, of the
extension by zero of the form `A` given on `D`. This means that `fun z => (ψ z).toReal` is locally
integrable on `U`, that `ψ z ≠ -∞` for almost every `z ∈ U`, and that the integral of this function
against the Levi form of g in the direction v equals the integral of g times `formValue (A z) v`
over `D`, for every smooth g with compact support in `U` and every vector v. Plurisubharmonicity of
`ψ` is not part of the definition, and neither is the integrability of the right-hand side.
The predicate is meant to be used together with `IsPSHOn ψ U`, which excludes the value +∞,
and `IsClosedZeroExtension`, which gives finite pairings
(`IsClosedZeroExtension.integrableOn_mul_formValue`). Alone it is weaker than the statement
that dd^c ψ is the current: the function ψ = +∞ satisfies it for the zero form, and the
Bochner integral of a non-integrable function is zero by convention. -/
def IsWeakLeviPotential (μ : Measure E) (D U : Set E) (A : E → E →L[ℂ] E) (ψ : E → EReal) :
    Prop :=
  LocallyIntegrableOn (fun z => (ψ z).toReal) U μ ∧ (∀ᵐ z ∂μ.restrict U, ψ z ≠ ⊥) ∧
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∀ v : E,
    ∫ z, (ψ z).toReal * leviValue g z v ∂μ = ∫ z in D, g z * formValue (A z) v ∂μ

/-- Potentials of a closed zero extension on every convex open subset of the ambient set. -/
theorem exists_convex_potential {D G U : Set E} {A : E → E →L[ℂ] E}
    (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hcl : IsClassicallyClosed D A)
    (hform : IsClosedZeroExtension (complexVolume E) D G A)
    (hdim : 2 ≤ Module.finrank ℂ E)
    (hU : IsOpen U) (hconv : Convex ℝ U) (hUG : U ⊆ G) :
    ∃ (ψ : E → EReal) (f : E → ℝ), IsPSHOn ψ U ∧
      IsWeakLeviPotential (complexVolume E) D U A ψ ∧
      ContDiffOn ℝ ∞ f (D ∩ U) ∧
      ∀ y ∈ D ∩ U, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v := by
  have hloc : ∀ x ∈ U, ∃ R : ℝ, 0 < R ∧ ∃ u : E → ℝ, IsWeakPotential D (ball x R) A u := by
    intro x hx
    obtain ⟨V₁, hV₁, hxV₁, hi⟩ := hform.1 x (hUG hx)
    obtain ⟨V₂, hV₂, hxV₂, ht⟩ := hform.2 x (hUG hx)
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV₁.inter hV₂) x ⟨hxV₁, hxV₂⟩
    have h4 : ball x (4 * (ε / 4)) ⊆ V₁ ∩ V₂ := by
      rwa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    refine ⟨ε / 4, by positivity, exists_local_potential hdim hD (by positivity) ?_ ?_⟩
    · exact fun a b => (hi a b).mono_set (inter_subset_inter_left D (h4.trans inter_subset_left))
    · exact fun f hf hc hs => ht f hf hc (hs.trans (h4.trans inter_subset_right))
  obtain ⟨w, hw⟩ := exists_weak_potential hD hU hconv
    (fun x hx => hform.1 x (hUG hx)) hloc
  obtain ⟨ψ, hψ, hψw⟩ := hw.exists_psh hU hD hp
  have hreal : (fun z => (ψ z).toReal) =ᵐ[(complexVolume E).restrict U] w := by
    filter_upwards [hψw] with z hz
    rw [hz, EReal.toReal_coe]
  have hweak := hw.congr_ae hU hreal.symm
  -- near each point of the original domain the potential is smooth
  have hsm : ∀ q ∈ D ∩ U, ∃ (V : Set E) (g : E → ℝ), IsOpen V ∧ q ∈ V ∧ ContDiffOn ℝ ∞ g V ∧
      (∀ z ∈ V, ψ z = g z) ∧ ∀ z ∈ V, ∀ v, leviValue g z v = formValue (A z) v := by
    intro q hq
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hD.inter hU) q hq
    have hBD : ball q ε ⊆ D := hεV.trans inter_subset_left
    have hBU : ball q ε ⊆ U := hεV.trans inter_subset_right
    obtain ⟨g₀, hg₀, hg₀A⟩ := exists_smooth_levi_potential isOpen_ball (convex_ball q ε)
      (hA.mono hBD) (fun x hx => hcl x (hBD hx))
    obtain ⟨H, hH, hHe, hH0⟩ := (hw.mono hBU).exists_sub
      (isWeakPotential_of_smooth isOpen_ball hBD hD hg₀ hg₀A) isOpen_ball
    let g : E → ℝ := fun z => g₀ z + H z
    have hg : ContDiffOn ℝ ∞ g (ball q ε) := hg₀.add hH
    have hgA : ∀ z ∈ ball q ε, ∀ v, leviValue g z v = formValue (A z) v := by
      intro z hz v
      have hn := isOpen_ball.mem_nhds hz
      rw [leviValue_add ((hg₀.contDiffAt hn).of_le (by simp))
        ((hH.contDiffAt hn).of_le (by simp)), hg₀A z hz, hH0 z hz, add_zero]
    have hsub : ball q (ε / 2) ⊆ ball q ε := ball_subset_ball (by linarith)
    let : ProperSpace E := FiniteDimensional.proper ℂ E
    obtain ⟨F, hF, hFg⟩ := exists_smooth_global isOpen_ball hg (isCompact_closedBall q (ε / 2))
      (closedBall_subset_ball (by linarith))
    have hgpsh : IsPSHOn (fun z => (g z : EReal)) (ball q (ε / 2)) := by
      apply (isPSHOn_of_levi (U := ball q (ε / 2)) (hF.of_le (by simp)) ?_).congr
      · intro z hz
        dsimp only
        rw [(hFg z (ball_subset_closedBall hz)).self_of_nhds]
      · intro z hz v
        rw [leviValue_congr_nhds (hFg z (ball_subset_closedBall hz)), hgA z (hsub hz)]
        exact hp z (hBD (hsub hz)) v
    refine ⟨ball q (ε / 2), g, isOpen_ball, mem_ball_self (half_pos hε), hg.mono hsub, ?_,
      fun z hz => hgA z (hsub hz)⟩
    apply (hψ.mono (hsub.trans hBU)).eqOn_of_ae_eq (μ := complexVolume E) isOpen_ball hgpsh
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub.trans hBU) hψw,
      ae_restrict_of_ae_restrict_of_subset hsub hHe] with z h1 h2
    rw [h1]
    simp only [g]
    rw [← h2]
    congr 1
    ring
  refine ⟨ψ, fun z => (ψ z).toReal, hψ, ⟨hweak.1, ?_, hweak.2⟩, ?_, ?_⟩
  · filter_upwards [hψw] with z hz
    rw [hz]
    exact EReal.coe_ne_bot _
  · intro q hq
    obtain ⟨V, g, hV, hqV, hg, hψg, -⟩ := hsm q hq
    apply ContDiffAt.contDiffWithinAt
    apply (hg.contDiffAt (hV.mem_nhds hqV)).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hqV] with z hz
    rw [hψg z hz, EReal.toReal_coe]
  · intro q hq
    obtain ⟨V, g, hV, hqV, hg, hψg, hgA⟩ := hsm q hq
    refine ⟨by dsimp only; rw [hψg q hqV, EReal.toReal_coe], fun v => ?_⟩
    rw [← hgA q hqV v]
    apply leviValue_congr_nhds
    filter_upwards [hV.mem_nhds hqV] with z hz
    rw [hψg z hz, EReal.toReal_coe]

/-- Theorem 1.2(b): on every open ball inside the ambient set, the extension by zero of the
form is the Levi form of a plurisubharmonic function that is smooth on the original domain. -/
theorem IsClosedZeroExtension.exists_potential_on_ball {D G : Set E} {A : E → E →L[ℂ] E}
    (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hcl : IsClassicallyClosed D A)
    (hform : IsClosedZeroExtension (complexVolume E) D G A)
    (hdim : 2 ≤ Module.finrank ℂ E) {x : E} {r : ℝ} (hB : ball x r ⊆ G) :
    ∃ (ψ : E → EReal) (f : E → ℝ), IsPSHOn ψ (ball x r) ∧
      IsWeakLeviPotential (complexVolume E) D (ball x r) A ψ ∧
      ContDiffOn ℝ ∞ f (D ∩ ball x r) ∧
      ∀ y ∈ D ∩ ball x r, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v :=
  exists_convex_potential hD hA hp hcl hform hdim isOpen_ball (convex_ball x r) hB

end Main

section TestPairing

/-! `IsClosedZeroExtension` is a local condition: the coefficients are locally integrable, and
every point has a neighborhood on which the exterior derivative test vanishes. The two
theorems of this section give the statements for an arbitrary test function with compact
support in the open set. A test function whose support leaves the set can have a divergent
pairing, and the Bochner integral is then zero by convention, so the support condition is part
of both statements. -/

variable {D G : Set E} {A : E → E →L[ℂ] E}

/-- If the extension by zero of the form `A` on `D` is closed on the open set `G`, then for
every smooth g with compact support in `G` the integrand of the exterior derivative test is
integrable over `D` and the test vanishes. The definition asks for this only for tests
supported in small neighborhoods. A partition of unity gives the general case. -/
theorem IsClosedZeroExtension.exteriorTest_eq_zero (hG : IsOpen G)
    (h : IsClosedZeroExtension (complexVolume E) D G A) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ G) (a b c : E) :
    IntegrableOn (fun z => cyclicValue (fderiv ℝ g z) (A z) a b c) D (complexVolume E) ∧
    exteriorTest (complexVolume E) D A g a b c = 0 := by
  have hi (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ G) :=
    cyclicValue_integrable (hf.of_le (by simp)) hfc Subset.rfl
      (h.1.compact hfc.isCompact hfs) a b c
  refine ⟨hi g hg hc hs, ?_⟩
  let Ω : TopologicalSpace.Opens E := ⟨G, hG⟩
  let L (φ : 𝓓(Ω, ℝ)) (z : E) := cyclicValue (fderiv ℝ φ z) (A z) a b c
  have hiL (φ : 𝓓(Ω, ℝ)) : IntegrableOn (L φ) D (complexVolume E) :=
    hi φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  let T : 𝓓(Ω, ℝ) →+ ℝ :=
    { toFun := fun φ => ∫ z in D, L φ z ∂complexVolume E
      map_zero' := by
        have he : L 0 = fun _ => 0 := by
          change (fun z => cyclicValue (fderiv ℝ (fun _ : E => (0 : ℝ)) z) (A z) a b c) = _
          simp [cyclicValue]
        simp [he]
      map_add' := by
        intro φ ψ
        rw [← integral_add (hiL φ) (hiL ψ)]
        apply integral_congr_ae
        filter_upwards with z
        have he : ⇑(φ + ψ) = (fun x => φ x + ψ x) := rfl
        have hd (u : 𝓓(Ω, ℝ)) := (u.contDiff.differentiable (by simp)) z
        simp only [L, he, fderiv_fun_add (hd φ) (hd ψ), cyclicValue, add_apply]
        ring }
  have hT : T = 0 := by
    apply AddMonoidHom.eq_zero_of_locally_vanishing
    intro x hx
    obtain ⟨W, hW, hxW, hw⟩ := h.2 x hx
    exact ⟨W, hW, hxW, fun φ hφW => hw φ φ.contDiff φ.hasCompactSupport hφW a b c⟩
  exact DFunLike.congr_fun hT (⟨g, hg, hc, hs⟩ : 𝓓(Ω, ℝ))

/-- If the extension by zero of the form `A` on the open set `D` is closed on `G`, then the
pairing of each diagonal coefficient with a continuous function with compact support in `G`
is finite. -/
theorem IsClosedZeroExtension.integrableOn_mul_formValue (hD : IsOpen D)
    (h : IsClosedZeroExtension (complexVolume E) D G A) {g : E → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ G) (v : E) :
    IntegrableOn (fun z => g z * formValue (A z) v) D (complexVolume E) := by
  rw [← integrable_indicator_iff hD.measurableSet]
  have heq : D.indicator (fun z => g z * formValue (A z) v) =
      (fun z => D.indicator (fun t => formValue (A t) v) z * g z) := by
    funext z
    by_cases hz : z ∈ D <;> simp [hz, mul_comm]
  rw [heq]
  exact integrable_mul_test (h.1.diagonal hD v) hg hc hs

end TestPairing

end KahlerExtension
