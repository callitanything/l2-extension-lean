module

public import KahlerExtension.OhsawaTakegoshi.RegularSolver
public import KahlerExtension.Foundations.Weak.BarTransport
public import KahlerExtension.Foundations.Levi.LeviChain
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import TauCeti.Analysis.Complex.LeviForm.Basic
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander

/-!
# The normal solution estimate from the Hörmander theorem

This proves the analytic input `HasNormalSolver` of the regular unit hyperplane case of
Lemma 2.3 from the smooth Kohn solution of the vendored PaperLib. Tangential coordinates
are rescaled so that the Levi form of the weight dominates a scalar multiple of the
coordinate norm equal to the normal curvature.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Linear coordinates whose distinguished variable is twice the normal functional. The
statement records a lower bound for the norm in these coordinates with the scale `s`. In the
construction the other directions are orthonormal up to the common scale `s`. -/
theorem exists_normal_coords {l : E →L[ℂ] ℂ} (hn : ‖l‖ = 1 / 2) {s : ℝ} (hs : 0 < s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i₀ : ι) (L : (ι → ℂ) ≃L[ℂ] E),
      (∀ ξ, l (L ξ) = ξ i₀ / 2) ∧
      ∀ ξ, s ^ 2 * ∑ j, ‖ξ j‖ ^ 2 ≤ ‖L ξ‖ ^ 2 + s ^ 2 * ‖ξ i₀‖ ^ 2 := by
  classical
  let y : E := (InnerProductSpace.toDual ℂ E).symm l
  let n : E := (2 : ℂ) • y
  have hy : ‖y‖ = 1 / 2 := by
    rw [← hn]
    exact (InnerProductSpace.toDual ℂ E).symm.norm_map l
  have hnn : ‖n‖ = 1 := by simp [n, norm_smul, hy]
  have hl : ∀ v, l v = inner ℂ n v / 2 := by
    intro v
    have h : inner ℂ y v = l v := InnerProductSpace.toDual_symm_apply
    rw [show inner ℂ n v = conj (2 : ℂ) * inner ℂ y v from inner_smul_left _ _ _, h, map_ofNat]
    ring
  have ho : Orthonormal ℂ ((↑) : ({n} : Set E) → E) := by
    refine ⟨?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    rintro ⟨v, rfl⟩
    exact hnn
  obtain ⟨t, b', hu, hb⟩ := ho.exists_orthonormalBasis_extension
  -- Reindexing by `Fin` keeps the coordinate space in `Type` when `E` is in `Type u`.
  let b : OrthonormalBasis (Fin (Fintype.card t)) ℂ E := b'.reindex (Fintype.equivFin t)
  let i₀ : Fin (Fintype.card t) := Fintype.equivFin t ⟨n, by simpa using hu⟩
  have hb0 : b i₀ = n := by simp [b, i₀, hb]
  let d : Fin (Fintype.card t) → ℂ := fun j => if j = i₀ then 1 else s
  have hd : ∀ j, IsUnit (d j) := by
    intro j
    by_cases h : j = i₀ <;> simp [d, h, hs.ne']
  let B : Basis (Fin (Fintype.card t)) ℂ E := b.toBasis.isUnitSMul hd
  let L : (Fin (Fintype.card t) → ℂ) ≃L[ℂ] E := B.equivFun.symm.toContinuousLinearEquiv
  have hL : ∀ ξ, L ξ = ∑ j, (ξ j * d j) • b j := by
    intro ξ
    change B.equivFun.symm ξ = _
    rw [Basis.equivFun_symm_apply]
    simp [B, Basis.isUnitSMul_apply, smul_smul]
  have hi : ∀ ξ j, inner ℂ (b j) (L ξ) = ξ j * d j := by
    intro ξ j
    rw [hL]
    exact b.orthonormal.inner_right_fintype _ j
  refine ⟨Fin (Fintype.card t), inferInstance, inferInstance, i₀, L, ?_, ?_⟩
  · intro ξ
    rw [hl, ← hb0, hi]
    simp [d]
  · intro ξ
    rw [← b.sum_sq_norm_inner_right (L ξ), Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun j => ‖inner ℂ (b j) (L ξ)‖ ^ 2) (Finset.mem_univ i₀)]
    have he : ∑ j ∈ Finset.univ.erase i₀, s ^ 2 * ‖ξ j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, ‖inner ℂ (b j) (L ξ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hi, norm_mul]
      simp only [d, ite_eq_right (Finset.ne_of_mem_erase hj), Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [he]
    nlinarith [sq_nonneg ‖inner ℂ (b i₀) (L ξ)‖]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The squared modulus of the affine normal coordinate is real smooth on E. -/
theorem normalCoord_sq_contDiff (a : E) (l : E →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun x => ‖normalCoord a l x‖ ^ 2) := by
  have h : ContDiff ℝ ∞ (normalCoord a l) :=
    (l.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  exact h.norm_sq ℝ

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Levi form of the logarithmic normal weight. -/
theorem leviValue_neg_log_discFactor (a : E) (l : E →L[ℂ] ℂ) (x v : E)
    (hx : 0 < discFactor (normalCoord a l) x) :
    leviValue (fun z => -Real.log (discFactor (normalCoord a l) z)) x v =
      ‖l v‖ ^ 2 / discFactor (normalCoord a l) x ^ 2 := by
  let g : E → ℝ := fun x => ‖normalCoord a l x‖ ^ 2
  have hg : ContDiff ℝ ∞ g := normalCoord_sq_contDiff a l
  have hlg : leviValue g x v = ‖l v‖ ^ 2 := by
    have h := leviValue_affine (f := fun q : ℂ => ‖q - 0‖ ^ 2) (-l a) l x v
      (by simpa using (contDiff_norm_sq ℝ (n := 2)).contDiffAt)
    rw [leviValue_norm_sub_sq] at h
    rw [← h]
    congr 1
    funext z
    simp [g, normalCoord, sub_eq_neg_add]
  have hfd : ∀ v, fderiv ℝ g x v = 2 * (conj (normalCoord a l x) * l v).re := by
    intro v
    have h := (((normalCoord_hasFDerivAt a l x).restrictScalars ℝ)).norm_sq
    rw [show fderiv ℝ g x = _ from h.fderiv]
    simp [Complex.inner, mul_comm]
    ring
  have hp : 0 < 1 - g x := hx
  let f : ℝ → ℝ := fun t => -Real.log (1 - t)
  have hf : ContDiffAt ℝ 2 f (g x) :=
    ((contDiffAt_const.sub contDiffAt_id).log hp.ne').neg
  have hd1 : ∀ t, 1 - t ≠ 0 → deriv f t = (1 - t)⁻¹ := by
    intro t ht
    have h := (((hasDerivAt_id t).const_sub 1).log ht).neg
    rw [show deriv f t = _ from h.deriv]
    simp [neg_div]
  have hd2 : deriv (deriv f) (g x) = ((1 - g x) ^ 2)⁻¹ := by
    have he : deriv f =ᶠ[𝓝 (g x)] fun t => (1 - t)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
        (show g x < 1 by linarith)] with t ht
      exact hd1 t (sub_pos.mpr ht).ne'
    rw [he.deriv_eq]
    have h := ((hasDerivAt_id (g x)).const_sub 1).inv hp.ne'
    rw [show deriv (fun t : ℝ => (1 - t)⁻¹) (g x) = _ from h.deriv]
    simp
  have h := leviValue_comp (hg.contDiffAt.of_le (by norm_num)) hf v
  change leviValue (f ∘ g) x v = ‖l v‖ ^ 2 / (1 - g x) ^ 2
  rw [h, hd1 _ hp.ne', hd2, hlg, hfd, hfd]
  have hs : (conj (normalCoord a l x) * l v).re ^ 2 +
      (conj (normalCoord a l x) * l (Complex.I • v)).re ^ 2 = g x * ‖l v‖ ^ 2 := by
    simp only [g, ← Complex.normSq_eq_norm_sq, map_smul, smul_eq_mul, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  field_simp
  nlinarith [hs]

/-- The weight whose exponential contains the power of the disc factor. -/
def tiltWeight (u : E → ℝ) (w : E → ℂ) (k : ℕ) (x : E) : ℝ :=
  u x + ((k : ℝ) + 1) * -Real.log (discFactor w x)

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Where the disc factor is positive, the exponential of minus the tilted weight equals e^{-u}
times the disc factor to the power k + 1. -/
theorem exp_neg_tiltWeight (u : E → ℝ) (w : E → ℂ) (k : ℕ) {x : E} (hx : 0 < discFactor w x) :
    Real.exp (-tiltWeight u w k x) = Real.exp (-u x) * discFactor w x ^ (k + 1) := by
  have h : -tiltWeight u w k x = -u x + ((k + 1 : ℕ) : ℝ) * Real.log (discFactor w x) := by
    unfold tiltWeight
    push_cast
    ring
  rw [h, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hx]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function -log (1 - |w|²), for the affine normal coordinate w, is of class C² at every
point where the disc factor is positive. -/
theorem neg_log_discFactor_contDiffAt (a : E) (l : E →L[ℂ] ℂ) {x : E}
    (hx : 0 < discFactor (normalCoord a l) x) :
    ContDiffAt ℝ 2 (fun z => -Real.log (discFactor (normalCoord a l) z)) x :=
  ((contDiffAt_const.sub ((normalCoord_sq_contDiff a l).contDiffAt.of_le (by norm_num))).log
    hx.ne').neg

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- For smooth u and the affine normal coordinate, the tilted weight is of class C² at every
point where the disc factor is positive. -/
theorem tiltWeight_contDiffAt {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (a : E) (l : E →L[ℂ] ℂ) (k : ℕ)
    {x : E} (hx : 0 < discFactor (normalCoord a l) x) :
    ContDiffAt ℝ 2 (tiltWeight u (normalCoord a l) k) x :=
  (hu.contDiffAt.of_le (by norm_num)).add
    (contDiffAt_const.mul (neg_log_discFactor_contDiffAt a l hx))

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where the disc factor is positive, the Levi form of the tilted weight is that of u plus
(k + 1) |l v|² / (1 - |w|²)². -/
theorem leviValue_tiltWeight {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (a : E) (l : E →L[ℂ] ℂ) (k : ℕ)
    {x : E} (hx : 0 < discFactor (normalCoord a l) x) (v : E) :
    leviValue (tiltWeight u (normalCoord a l) k) x v = leviValue u x v +
      ((k : ℝ) + 1) * (‖l v‖ ^ 2 / discFactor (normalCoord a l) x ^ 2) := by
  have hc := neg_log_discFactor_contDiffAt a l hx
  rw [← leviValue_neg_log_discFactor a l x v hx, ← leviValue_const_mul _ hc,
    ← leviValue_add (hu.contDiffAt.of_le (by norm_num)) (contDiffAt_const.mul hc)]
  rfl

/-- PaperLib uses the same normalization of the Levi form. -/
theorem re_leviForm_eq_leviValue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℝ) (x v : V) :
    (TauCeti.leviForm f x v v).re = leviValue f x v := by
  rw [TauCeti.re_leviForm_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the Levi form of the smooth function u is positive definite at every point of the compact
set K, it is bounded below on K by δ ‖v‖² for one δ > 0. -/
theorem exists_levi_lower {K : Set E} (hK : IsCompact K) {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hl : ∀ z ∈ K, ∀ v : E, v ≠ 0 → 0 < leviValue u z v) :
    ∃ δ > 0, ∀ z ∈ K, ∀ v : E, δ * ‖v‖ ^ 2 ≤ leviValue u z v := by
  have hB : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨c, hc, h⟩ := hK.exists_pos_mul_sq_norm_le_re_leviForm hB.continuousOn
    (fun x hx v hv => by
      rw [← TauCeti.leviForm_def, re_leviForm_eq_leviValue]
      exact hl x hx v hv)
  refine ⟨c, hc, fun x hx v => ?_⟩
  have := h x hx v
  rwa [← TauCeti.leviForm_def, re_leviForm_eq_leviValue] at this

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The negative reciprocal -1/r of a strict defining function r < 0 is a plurisubharmonic
exhaustion in the sense of PaperLib, and it may be read in affine coordinates. -/
theorem preimage_isPseudoconvex {ι : Type} [Fintype ι] {D : Set E}
    (hD : IsRegularStrictSublevel D) (a : E) (L : (ι → ℂ) ≃L[ℂ] E) :
    Complex.IsPseudoconvex {ξ : ι → ℂ | a + L ξ ∈ D} := by
  have hopen := hD.isOpen
  obtain ⟨hcompact, W, r, hW, hDW, hr, hDr, hlev, _⟩ := hD
  have hneg : ∀ z ∈ D, r z < 0 := fun z hz => by
    rw [hDr] at hz
    exact hz.2
  let f : ℝ → ℝ := fun t => -t⁻¹
  have hd1 : ∀ t : ℝ, t ≠ 0 → deriv f t = (t ^ 2)⁻¹ := by
    intro t ht
    rw [show deriv f t = _ from (hasDerivAt_inv ht).neg.deriv, neg_neg]
  have hd2 : ∀ t : ℝ, t < 0 → 0 ≤ deriv (deriv f) t := by
    intro t ht
    have he : deriv f =ᶠ[𝓝 t] fun t => (t ^ 2)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds ht] with q hq
      exact hd1 q (ne_of_lt hq)
    have h := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne)).deriv
    rw [he.deriv_eq, show deriv (fun t : ℝ => (t ^ 2)⁻¹) t = _ from h]
    apply div_nonneg _ (sq_nonneg _)
    norm_num
    linarith
  let ψ : E → ℝ := f ∘ r
  have hfc : ∀ t : ℝ, t < 0 → ContDiffAt ℝ 2 f t := fun t ht => (contDiffAt_inv ℝ ht.ne).neg
  have hrc : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hψ : ContDiffOn ℝ 2 ψ D := fun z hz =>
    ((hfc _ (hneg z hz)).comp z hrc.contDiffAt).contDiffWithinAt
  have hpsh : Complex.IsPlurisubharmonicOn (fun z => (ψ z : EReal)) D := by
    rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hopen hψ]
    intro z hz v
    rw [re_leviForm_eq_leviValue]
    change 0 ≤ leviValue (f ∘ r) z v
    rw [leviValue_comp hrc.contDiffAt (hfc _ (hneg z hz)), hd1 _ (hneg z hz).ne]
    have h0 : 0 ≤ leviValue r z v := by
      by_cases hv : v = 0
      · subst v
        simp [leviValue, secondReal]
      · exact (hlev z (hDW (subset_closure hz)) v hv).le
    have h2 := hd2 _ (hneg z hz)
    positivity
  have hsub : ∀ c : ℝ, IsCompact {z ∈ D | ψ z ≤ c} := by
    intro c
    by_cases hc : 0 < c
    · have heq : {z ∈ D | ψ z ≤ c} = closure D ∩ {z | r z ≤ -c⁻¹} := by
        ext z
        have key : r z < 0 → (ψ z ≤ c ↔ r z ≤ -c⁻¹) := by
          intro hz
          change -(r z)⁻¹ ≤ c ↔ _
          rw [← inv_neg, inv_le_comm₀ (neg_pos.mpr hz) hc, le_neg]
        constructor
        · rintro ⟨hz, hzc⟩
          exact ⟨subset_closure hz, (key (hneg z hz)).mp hzc⟩
        · rintro ⟨hz, hzc⟩
          have hzn : r z < 0 := lt_of_le_of_lt hzc (neg_neg_of_pos (inv_pos.mpr hc))
          refine ⟨?_, (key hzn).mpr hzc⟩
          rw [hDr]
          exact ⟨hDW hz, hzn⟩
      rw [heq]
      exact hcompact.inter_right (isClosed_le hr.continuous continuous_const)
    · have heq : {z ∈ D | ψ z ≤ c} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hz, hzc⟩
        have : 0 < -(r z)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hneg z hz))
        exact hc (this.trans_le hzc)
      rw [heq]
      exact isCompact_empty
  let e : (ι → ℂ) ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addLeft a)
  have he : ∀ ξ, e ξ = a + L ξ := fun ξ => rfl
  refine ⟨hopen.preimage e.continuous, fun ξ => ψ (a + L ξ), ?_, ?_, ?_⟩
  · exact hψ.continuousOn.comp e.continuous.continuousOn (fun ξ hξ => hξ)
  · have h := hpsh.comp_continuousLinearMap_add_const (L : (ι → ℂ) →L[ℂ] E) a
    simpa only [add_comm a, ContinuousLinearEquiv.coe_coe] using h
  · intro c
    exact e.isCompact_preimage.mpr (hsub c)

/-- A function that is continuous and nonnegative on an open set is integrable there exactly when
its extended nonnegative integral over the set is finite. -/
theorem integrableOn_iff_lintegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {Ω : Set X} (hΩ : IsOpen Ω) {g : X → ℝ}
    (hg : ContinuousOn g Ω) (h0 : ∀ z ∈ Ω, 0 ≤ g z) :
    IntegrableOn g Ω μ ↔ ∫⁻ z in Ω, ENNReal.ofReal (g z) ∂μ < ⊤ := by
  have hae : 0 ≤ᵐ[μ.restrict Ω] g :=
    (ae_restrict_mem hΩ.measurableSet).mono h0
  rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal hae]
  exact and_iff_right (hg.aestronglyMeasurable hΩ.measurableSet)

/-- The smooth Kohn solution with extended integrals. Minimality is stated against every
holomorphic function, including those of infinite weighted norm. -/
theorem kohn_solution {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℂ)}
    [μ.IsAddHaarMeasure] {Ω : Set (ι → ℂ)} (hΩ : Complex.IsPseudoconvex Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hcp : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) Ω)
    (hcl : Complex.IsDelBarClosedOn f Ω)
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal ((∑ j, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) ∂μ < ⊤) :
    ∃ U : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ U Ω ∧
      (∀ z ∈ Ω, ∀ j, TauCeti.conjWirtingerDeriv U z (Pi.single j 1) = f j z) ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-φ z)) ∂μ ≤
        ∫⁻ z in Ω, ENNReal.ofReal ((∑ j, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) ∂μ ∧
      ∀ p : (ι → ℂ) → ℂ, DifferentiableOn ℂ p Ω →
        ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-φ z)) ∂μ ≤
          ∫⁻ z in Ω, ENNReal.ofReal (‖U z - p z‖ ^ 2 * Real.exp (-φ z)) ∂μ := by
  have ho := hΩ.isOpen
  have hexp : ContinuousOn (fun z => Real.exp (-φ z)) Ω := hφ.continuousOn.neg.rexp
  have hFc : ContinuousOn (fun z => (∑ j, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) Ω :=
    ((continuousOn_finsetSum _ fun j _ => ((hf j).continuousOn.norm.pow 2)).div hc
      fun z hz => (hcp z hz).ne').mul hexp
  have hF0 : ∀ z ∈ Ω, 0 ≤ (∑ j, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) := fun z hz => by
    have := hcp z hz
    positivity
  have hFi := (integrableOn_iff_lintegral ho hFc hF0).mpr hfin
  obtain ⟨U, hU, hUd, hUi, horth, hle⟩ :=
    Complex.exists_contDiffOn_hormander_l2_of_isPseudoconvex (μ := μ) hΩ hφ hc hcp hlevi hf hcl hFi
  have hnn : ∀ g : (ι → ℂ) → ℂ, ∀ z ∈ Ω, 0 ≤ ‖g z‖ ^ 2 * Real.exp (-φ z) :=
    fun g z _ => by positivity
  have conv : ∀ {g : (ι → ℂ) → ℝ}, IntegrableOn g Ω μ → (∀ z ∈ Ω, 0 ≤ g z) →
      ENNReal.ofReal (∫ z in Ω, g z ∂μ) = ∫⁻ z in Ω, ENNReal.ofReal (g z) ∂μ := by
    intro g hg h0
    exact ofReal_integral_eq_lintegral_ofReal hg ((ae_restrict_mem ho.measurableSet).mono h0)
  refine ⟨U, hU, hUd, ?_, ?_⟩
  · rw [← conv hUi (hnn U), ← conv hFi hF0]
    exact ENNReal.ofReal_le_ofReal hle
  · intro p hp
    have hpc := hp.continuousOn
    have hUc := hU.continuousOn
    by_cases htop : ∫⁻ z in Ω, ENNReal.ofReal (‖U z - p z‖ ^ 2 * Real.exp (-φ z)) ∂μ < ⊤
    swap
    · rw [not_lt_top_iff.mp htop]
      exact le_top
    have hdi : IntegrableOn (fun z => ‖U z - p z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
      (integrableOn_iff_lintegral ho (((hUc.sub hpc).norm.pow 2).mul hexp)
        (hnn fun z => U z - p z)).mpr htop
    have hpi : IntegrableOn (fun z => ‖p z‖ ^ 2 * Real.exp (-φ z)) Ω μ := by
      refine Integrable.mono' ((hUi.const_mul 2).add (hdi.const_mul 2))
        (((hpc.norm.pow 2).mul hexp).aestronglyMeasurable ho.measurableSet) ?_
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖p z‖ ≤ ‖U z‖ + ‖U z - p z‖ := by
        have := norm_sub_le (U z) (U z - p z)
        simpa using this
      have h2 : ‖p z‖ ^ 2 ≤ 2 * ‖U z‖ ^ 2 + 2 * ‖U z - p z‖ ^ 2 := by
        nlinarith [norm_nonneg (p z), sq_nonneg (‖U z‖ - ‖U z - p z‖)]
      calc _ ≤ (2 * ‖U z‖ ^ 2 + 2 * ‖U z - p z‖ ^ 2) * Real.exp (-φ z) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = _ := by simp only [Pi.add_apply]; ring
    have hcr : IntegrableOn (fun z => conj (U z) * p z * Real.exp (-φ z)) Ω μ := by
      refine Integrable.mono' (hUi.add hpi) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (((Complex.continuous_conj.comp_continuousOn hUc).mul hpc).mul
          (Complex.continuous_ofReal.comp_continuousOn hexp)).aestronglyMeasurable ho.measurableSet
      · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h2 : ‖U z‖ * ‖p z‖ ≤ ‖U z‖ ^ 2 + ‖p z‖ ^ 2 := by
          nlinarith [sq_nonneg (‖U z‖ - ‖p z‖), sq_nonneg ‖U z‖, sq_nonneg ‖p z‖]
        calc _ ≤ (‖U z‖ ^ 2 + ‖p z‖ ^ 2) * Real.exp (-φ z) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = _ := by simp only [Pi.add_apply]; ring
    have hz : ∫ z in Ω, (conj (U z) * p z * Real.exp (-φ z)).re ∂μ = 0 := by
      have h := integral_re hcr
      rw [horth p hp hpi] at h
      simpa using h
    rw [← conv hUi (hnn U), ← conv hdi (hnn fun z => U z - p z)]
    apply ENNReal.ofReal_le_ofReal
    have hre : IntegrableOn (fun z => (conj (U z) * p z * Real.exp (-φ z)).re) Ω μ := hcr.re
    calc _ ≤ ∫ z in Ω, (‖U z - p z‖ ^ 2 * Real.exp (-φ z) +
            2 * (conj (U z) * p z * Real.exp (-φ z)).re) ∂μ := by
          apply integral_mono hUi (hdi.add (hre.const_mul 2))
          intro z
          have h : ‖U z‖ ^ 2 ≤ ‖U z - p z‖ ^ 2 + 2 * (conj (U z) * p z).re := by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
              Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            nlinarith [sq_nonneg (p z).re, sq_nonneg (p z).im]
          have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-φ z)).le
          simp only [Pi.add_apply, Complex.re_mul_ofReal]
          linarith [h']
      _ = _ := by
          rw [integral_add hdi (hre.const_mul 2), integral_const_mul, hz]
          simp

/-- The analytic estimate on a regular strict sublevel. -/
theorem hasDiscSolutions_of_isRegularStrictSublevel {D : Set E} (hD : IsRegularStrictSublevel D)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hl : ∀ z ∈ closure D, ∀ v : E, v ≠ 0 → 0 < leviValue u z v)
    (a : E) {l : E →L[ℂ] ℂ} (hn : ‖l‖ = 1 / 2)
    (hm : ∀ x ∈ D, 3 / 4 ≤ discFactor (normalCoord a l) x) :
    HasDiscSolutions (complexVolume E) D (normalCoord a l) u l := by
  intro k b hb hbt hbfin
  have hDo := hD.isOpen
  let w := normalCoord a l
  have hη : ∀ x ∈ D, 0 < discFactor w x := fun x hx => lt_of_lt_of_le (by norm_num) (hm x hx)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hlow⟩ := exists_levi_lower hD.1 hu hl
  -- the tangential scale
  let s : ℝ := ((k : ℝ) + 1) / δ + 1
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ((k : ℝ) + 1) / δ := by positivity
    linarith
  have hs : (k : ℝ) + 1 ≤ δ * s ^ 2 := by
    have h1 : δ * s = (k : ℝ) + 1 + δ := by
      simp only [s]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_pos hδ (by linarith : 0 < s)).le]
  obtain ⟨ι, _, _, i₀, L, hlL, hLnorm⟩ := exists_normal_coords hn (by linarith : 0 < s)
  let T : (ι → ℂ) → E := fun ξ => a + L ξ
  let Ω : Set (ι → ℂ) := {ξ | a + L ξ ∈ D}
  let e : (ι → ℂ) ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addLeft a)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_const.add ((L : (ι → ℂ) →L[ℂ] E).restrictScalars ℝ).contDiff
  have hTm : MapsTo T Ω D := fun ξ hξ => hξ
  have hΩ : Complex.IsPseudoconvex Ω := preimage_isPseudoconvex hD a L
  -- the pulled back volume
  let μ : Measure (ι → ℂ) := (complexVolume E).map L.symm
  have : μ.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map _
  have hmp : MeasurePreserving e μ (complexVolume E) := by
    have h1 : MeasurePreserving L μ (complexVolume E) := by
      refine ⟨L.continuous.measurable, ?_⟩
      change ((complexVolume E).map L.symm).map L = _
      rw [Measure.map_map L.continuous.measurable L.symm.continuous.measurable]
      have : (L ∘ L.symm : E → E) = id := funext fun x => L.apply_symm_apply x
      rw [this, Measure.map_id]
    exact (measurePreserving_add_left (complexVolume E) a).comp h1
  have hint : ∀ g : E → ℝ≥0∞, ∫⁻ ξ in Ω, g (a + L ξ) ∂μ = ∫⁻ x in D, g x ∂(complexVolume E) :=
    fun g => hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g D
  let Φ : E → ℝ := tiltWeight u w k
  have hΦ : ∀ x ∈ D, ContDiffAt ℝ 2 Φ x := fun x hx => tiltWeight_contDiffAt hu a l k (hη x hx)
  have hmass : ∀ F : E → ℂ, powerMass (complexVolume E) D w u (k + 1) F =
      ∫⁻ ξ in Ω, ENNReal.ofReal (‖F (a + L ξ)‖ ^ 2 * Real.exp (-Φ (a + L ξ))) ∂μ := by
    intro F
    rw [hint fun x => ENNReal.ofReal (‖F x‖ ^ 2 * Real.exp (-Φ x))]
    apply setLIntegral_congr_fun hDo.measurableSet
    intro x hx
    simp only [Φ]
    rw [exp_neg_tiltWeight u w k (hη x hx), mul_assoc]
  -- the data in coordinates
  let c : (ι → ℂ) → ℝ := fun ξ => ((k : ℝ) + 1) / (4 * discFactor w (a + L ξ) ^ 2)
  let f : ι → (ι → ℂ) → ℂ := fun j ξ => if j = i₀ then b (a + L ξ) / 2 else 0
  have hηc : Continuous (discFactor w) :=
    continuous_const.sub (normalCoord_sq_contDiff a l).continuous
  have hcc : ContinuousOn c Ω := by
    apply continuousOn_const.div
    · exact (continuous_const.mul ((hηc.comp hT.continuous).pow 2)).continuousOn
    · intro ξ hξ
      exact mul_ne_zero four_ne_zero (pow_ne_zero 2 (hη _ hξ).ne')
  have hcp : ∀ ξ ∈ Ω, 0 < c ξ := by
    intro ξ hξ
    have := hη _ hξ
    positivity
  have hφ : ContDiffOn ℝ 2 (fun ξ => Φ (a + L ξ)) Ω := fun ξ hξ =>
    ((hΦ _ hξ).comp ξ (hT.contDiffAt.of_le (by norm_num))).contDiffWithinAt
  have hlevi : ∀ ξ ∈ Ω, ∀ v : ι → ℂ, c ξ * ∑ j, ‖v j‖ ^ 2 ≤
      (TauCeti.leviForm (fun ξ => Φ (a + L ξ)) ξ v v).re := by
    intro ξ hξ v
    have hx : a + L ξ ∈ D := hξ
    have h1 : (TauCeti.leviForm (fun ξ => Φ (a + L ξ)) ξ v v).re = leviValue Φ (a + L ξ) (L v) :=
      (re_leviForm_eq_leviValue _ ξ v).trans <|
        leviValue_affine a (L : (ι → ℂ) →L[ℂ] E) ξ v (hΦ _ hx)
    rw [h1, leviValue_tiltWeight hu a l k (hη _ hx), hlL]
    have h2 := hlow _ (subset_closure hx) (L v)
    have h3 := mul_le_mul_of_nonneg_left (hLnorm v) hδ.le
    have hc1 : c ξ ≤ (k : ℝ) + 1 := by
      have h4 := hm _ hx
      apply div_le_self hk.le
      change 1 ≤ 4 * discFactor (normalCoord a l) (a + L ξ) ^ 2
      nlinarith
    have h5 : ((k : ℝ) + 1) * (‖v i₀ / 2‖ ^ 2 / discFactor (normalCoord a l) (a + L ξ) ^ 2) =
        c ξ * ‖v i₀‖ ^ 2 := by
      have := (hη _ hx).ne'
      simp only [c, w, norm_div, Complex.norm_ofNat] at this ⊢
      field_simp
      norm_num
    rw [h5]
    have h6 : ‖v i₀‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    have h7 := mul_le_mul_of_nonneg_right (hc1.trans hs) (sub_nonneg.mpr h6)
    nlinarith
  have hbd : ∀ ξ ∈ Ω, DifferentiableAt ℝ b (a + L ξ) := fun ξ hξ =>
    (hb.contDiffAt (hDo.mem_nhds hξ)).differentiableAt (by norm_num)
  have hbT : ContDiffOn ℝ ∞ (fun ξ => b (a + L ξ)) Ω := hb.comp hT.contDiffOn hTm
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) Ω := by
    intro j
    by_cases hj : j = i₀
    · simp only [f, hj, ite_true]
      exact hbT.div_const 2
    · simp only [f, hj, ite_false]
      exact contDiffOn_const
  have hf0 : ∀ ξ ∈ Ω, ∀ i j, i ≠ j →
      TauCeti.conjWirtingerDeriv (f j) ξ (Pi.single i 1) = 0 := by
    intro ξ hξ i j hij
    rw [conjWirtingerDeriv_eq_half_barD]
    by_cases hj : j = i₀
    · have hfj : f j = fun ξ => (fun x => b x / 2) (a + L ξ) := by
        funext ξ
        simp [f, hj]
      have hzero : barD b (a + L ξ) (L (Pi.single i 1)) = 0 := by
        apply hbt _ hξ
        rw [hlL, Pi.single_eq_of_ne (by rw [← hj]; exact hij.symm), zero_div]
      have hhalf : barD (fun x => b x / 2) (a + L ξ) (L (Pi.single i 1)) = 0 := by
        have h := barD_mul (hbd ξ hξ) (differentiableAt_const (2⁻¹ : ℂ)) (L (Pi.single i 1))
        simp_rw [div_eq_mul_inv]
        rw [h, hzero, barD_eq_zero (differentiableAt_const _)]
        simp
      have hd : DifferentiableAt ℝ (fun x => b x / 2) (a + L ξ) := by
        simp_rw [div_eq_mul_inv]
        exact (hbd ξ hξ).mul_const _
      have h := barD_comp_affine a (L : (ι → ℂ) →L[ℂ] E) ξ (Pi.single i 1) hd
      rw [hfj]
      rw [show barD (fun ξ => (fun x => b x / 2) (a + L ξ)) ξ (Pi.single i 1) = 0 from
        h.trans hhalf, zero_div]
    · have hfj : f j = fun _ => 0 := by
        funext ξ
        simp [f, hj]
      rw [hfj, barD_eq_zero (differentiableAt_const _), zero_div]
  have hcl : Complex.IsDelBarClosedOn f Ω := by
    intro ξ hξ i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hf0 ξ hξ i j hij, hf0 ξ hξ j i (Ne.symm hij)]
  have hsum : ∀ ξ, ∑ j, ‖f j ξ‖ ^ 2 = ‖b (a + L ξ)‖ ^ 2 / 4 := by
    intro ξ
    rw [Finset.sum_eq_single i₀]
    · simp only [f, ite_true, norm_div, Complex.norm_ofNat]
      ring
    · intro j _ hj
      simp [f, hj]
    · simp
  have hrhs : ∫⁻ ξ in Ω, ENNReal.ofReal ((∑ j, ‖f j ξ‖ ^ 2) / c ξ * Real.exp (-Φ (a + L ξ))) ∂μ =
      ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * powerMass (complexVolume E) D w u (k + 3) b := by
    simp_rw [hsum]
    rw [hint fun x => ENNReal.ofReal (‖b x‖ ^ 2 / 4 /
      (((k : ℝ) + 1) / (4 * discFactor w x ^ 2)) * Real.exp (-Φ x)), powerMass,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun hDo.measurableSet
    intro x hx
    simp only [Φ]
    rw [exp_neg_tiltWeight u w k (hη x hx), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := (hη x hx).ne'
    field_simp
    ring
  obtain ⟨U, hU, hUd, hUle, hUmin⟩ := kohn_solution (μ := μ) hΩ hφ hcc hcp hlevi hf hcl
    (by rw [hrhs]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbfin)
  -- transport back
  let G : E → ℂ := fun x => U (-L.symm a + L.symm x)
  have hback : ∀ ξ, -L.symm a + L.symm (a + L ξ) = ξ := by
    intro ξ
    simp
  have hfwd : ∀ x, a + L (-L.symm a + L.symm x) = x := by
    intro x
    simp
  have hGT : ∀ ξ, G (a + L ξ) = U ξ := fun ξ => by simp only [G, hback]
  have hSm : MapsTo (fun x => -L.symm a + L.symm x) D Ω := by
    intro x hx
    change a + L (-L.symm a + L.symm x) ∈ D
    rwa [hfwd]
  have hS : ContDiff ℝ ∞ (fun x : E => -L.symm a + L.symm x) :=
    contDiff_const.add ((L.symm : E →L[ℂ] (ι → ℂ)).restrictScalars ℝ).contDiff
  refine ⟨G, hU.comp hS.contDiffOn hSm, ?_, ?_, ?_⟩
  · intro x hx v
    have hξ := hSm hx
    have hUa : DifferentiableAt ℝ U (-L.symm a + L.symm x) :=
      (hU.contDiffAt (hΩ.isOpen.mem_nhds hξ)).differentiableAt (by norm_num)
    have h1 : barD G x v = barD U (-L.symm a + L.symm x) (L.symm v) :=
      barD_comp_affine (-L.symm a) (L.symm : E →L[ℂ] (ι → ℂ)) x v hUa
    have h2 := conjWirtingerDeriv_eq_half_barD U (-L.symm a + L.symm x) (L.symm v)
    have h3 : barD U (-L.symm a + L.symm x) (L.symm v) = conj (L.symm v i₀) * b x := by
      rw [show barD U (-L.symm a + L.symm x) (L.symm v) =
        2 * TauCeti.conjWirtingerDeriv U (-L.symm a + L.symm x) (L.symm v) by rw [h2]; ring,
        conjLinear_coordinates, Finset.sum_eq_single i₀]
      · rw [hUd _ hξ]
        simp only [f, ite_true, hfwd]
        ring
      · intro j _ hj
        rw [hUd _ hξ]
        simp [f, hj]
      · simp
    have h4 : l v = L.symm v i₀ / 2 := by
      rw [← hlL, L.apply_symm_apply]
    rw [h1, h3, h4, map_div₀, map_ofNat]
    ring
  · rw [hmass]
    simp_rw [hGT]
    have h := mul_le_mul_right (hUle.trans_eq hrhs) ((k : ℝ≥0∞) + 1)
    refine h.trans_eq ?_
    have hk' : (k : ℝ≥0∞) + 1 = ENNReal.ofReal ((k : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp
    rw [hk', ← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne',
      ENNReal.ofReal_one, one_mul]
  · intro p hp
    rw [hmass, hmass]
    simp_rw [hGT]
    apply hUmin (fun ξ => p (a + L ξ))
    exact hp.comp ((differentiable_const a).add
      (L : (ι → ℂ) →L[ℂ] E).differentiable).differentiableOn hTm

/-- The regular unit hyperplane case of Lemma 2.3 with constant 16π. -/
theorem hasRegularHyperplaneExtension_one :
    HasRegularHyperplaneExtension.{u} 1 regularHyperplaneConstant :=
  hasRegularHyperplaneExtension_of_normalSolver fun _ _ _ _ _ _ _ hD _ hu hl a _ hn hm =>
    hasDiscSolutions_of_isRegularStrictSublevel hD hu hl a hn hm

end KahlerExtension
