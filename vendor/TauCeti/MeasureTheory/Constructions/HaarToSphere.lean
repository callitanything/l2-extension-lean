/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz
-/
-- Modified copy of TauCeti/MeasureTheory/Constructions/HaarToSphere.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Group.Integral

/-!
# Integration in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive
Haar measure `μ`.  Mathlib's `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`
identifies `μ` on `E \ {0}` with the product of the surface measure `μ.toSphere` on the unit
sphere and the radial measure `r ^ (d - 1) dr` on `(0, ∞)`, but upstream only integrates radial
functions against it (`MeasureTheory.integral_fun_norm_addHaar`).  This file records the
integral formula for an arbitrary integrable function, in both orders of integration,

`∫ x, f x ∂μ = ∫ u ∈ S, ∫ r in (0, ∞), r ^ (d - 1) • f (r • u) ∂μ.toSphere`
`             = ∫ r in (0, ∞), r ^ (d - 1) • ∫ u ∈ S, f (r • u) ∂μ.toSphere`,

and uses the first for a radial fundamental theorem of calculus: for a `C¹` function `f` with
compact support,

`∫ x, ‖x‖ ^ (-d) * f' x x ∂μ = -(d * μ (ball 0 1)) * f 0`.

In the language of distributions the second formula says that the vector field `x / ‖x‖ ^ d`
has divergence `d μ(ball 0 1) δ₀`; it is the flux computation behind the fundamental solution of
the Laplacian.

Measurable sets with null positive-ray slices are Haar-null; radial graphs are a special case.
Haar almost-everywhere predicates also transfer to sphere directions and positive radii.

Public formalization references:
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).

## Main declarations

* `TauCeti.integral_volumeIoiPow`: integration against Mathlib's radial measure
  `MeasureTheory.Measure.volumeIoiPow k` is integration on `(0, ∞)` against the weight `r ^ k`.
* `TauCeti.integral_eq_integral_toSphere_integral_Ioi`: integration in polar coordinates, with
  the sphere variable outermost.
* `TauCeti.integral_eq_integral_Ioi_integral_toSphere`: integration in polar coordinates, with
  the radial variable outermost.
* `TauCeti.integrable_iff_integrable_prod_toSphere`: a function is integrable if and only if its
  transport to the product of the unit sphere and the positive half-line is integrable.
* `TauCeti.lintegral_volumeIoiPow`, `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`: the
  analogues of the first two for nonnegative functions, with no integrability hypothesis.
* `TauCeti.lintegral_fun_norm_addHaar`: the lower integral of a radial function `x ↦ f ‖x‖` is
  `d μ(ball 0 1) ∫⁻ r in (0, ∞), rᵈ⁻¹ f r`; `TauCeti.setLIntegral_preimage_norm_Ioo_le` bounds its
  integral over an annulus.
* `TauCeti.quasiMeasurePreserving_norm`: the norm maps `μ` to a measure absolutely continuous with
  respect to Lebesgue measure on `ℝ`, so almost-everywhere properties of radii hold at almost every
  point; `TauCeti.ae_restrict_preimage_norm` is the restricted form.
* `TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self`: the radial fundamental theorem
  of calculus.
* `ContinuousOn.integral_toSphere_smul`: the sphere integrals `r ↦ ∫ u ∈ S, f (r • u)` depend
  continuously on the radius `r ∈ [0, R]` when `f` is continuous on the closed ball of radius
  `R`; `ContinuousOn.integral_toSphere_smul_uncurry` allows the integrand to depend on the
  direction `u` as well, and the radius to range over `[a, R]` for `f` continuous on a shell.
* `TauCeti.setIntegral_ball_zero_eq_integral_Ioo`,
  `TauCeti.integral_Ioo_pow_mul_toSphere_real_univ`: integration over a ball about the origin in
  polar coordinates, and the corresponding formula for the measure of the ball.
* `TauCeti.setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo`: integration over a spherical
  shell about the origin in polar coordinates.
* `TauCeti.integrableOn_fun_norm_sub_addHaar`: a function of the distance to a point `c` is
  integrable on a ball about `c` if and only if its radial integrand is integrable.
* `TauCeti.setIntegral_ball_fun_norm_addHaar`: the integral of a radial function over a ball about
  the origin in polar coordinates.
* `MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm`: the profile of a
  locally integrable radial function is locally integrable on `(0, ∞)`.
* `TauCeti.integrable_iff_integrableOn_Ioi_of_radial`,
  `TauCeti.integral_eq_smul_integral_Ioi_of_radial`,
  `TauCeti.integral_eq_mul_integral_Ioi_of_radial`: integrability and polar-coordinate integral of
  a radial function along a unit ray.
* `LinearIsometryEquiv.map_toSphere`: a linear isometric equivalence carries the surface
  measure of `μ` to the surface measure of the image of `μ`.
* `MeasureTheory.Measure.isNegInvariant_toSphere`, `MeasureTheory.Measure.integral_coe_toSphere`,
  `MeasureTheory.Measure.integral_inner_coe_toSphere`: the sphere measure is antipodally
  invariant and has barycentre zero.
* `MeasureTheory.Measure.toSphere_singleton`: points are null in dimension at least two.
* `ContinuousOn.hasDerivAt_setIntegral_ball`: the derivative in the radius of the integral of a
  continuous function over a ball is its integral over the sphere of that radius.

The antipodal-invariance and singleton lemmas are adapted from Giada Franz's local
formalization of Hersch's balancing lemma.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstruct a nonzero vector from its unit direction and positive radius. -/
theorem homeomorphUnitSphereProd_snd_smul_fst (x : ({0}ᶜ : Set E)) :
    ((homeomorphUnitSphereProd E x).2 : ℝ) •
      ((homeomorphUnitSphereProd E x).1 : E) = (x : E) := by
  simpa only [homeomorphUnitSphereProd_symm_apply_coe] using
    congrArg (fun y : ({0}ᶜ : Set E) ↦ (y : E))
      ((homeomorphUnitSphereProd E).symm_apply_apply x)

end TauCeti

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against `MeasureTheory.Measure.volumeIoiPow k` is integration on `(0, ∞)`
against the weight `r ^ k`. -/
theorem integral_volumeIoiPow (k : ℕ) (h : ℝ → F) :
    ∫ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) = ∫ r in Ioi (0 : ℝ), r ^ k • h r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi fun r ↦ (ENNReal.ofReal (r ^ k)).toReal • h r]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]

omit [NormedSpace ℝ F] [Nontrivial E] in
/-- **Polar coordinates for integrability.** A function is integrable for `μ` if and only if its
transport `(u, r) ↦ f (r • u)` is integrable for the product of `μ.toSphere` and the radial
measure. -/
theorem integrable_iff_integrable_prod_toSphere (f : E → F) :
    Integrable f μ ↔
      Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : E) 0] using norm_eq_of_mem_sphere θ⟩
    exact iff_of_true .of_subsingleton .of_isEmpty
  have hg : (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E))) ∘
      homeomorphUnitSphereProd E = f ∘ Subtype.val :=
    funext fun x ↦ congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd E).measurableEmbedding, hg,
    ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl, IntegrableOn,
    restrict_compl_singleton]

/-- The polar-coordinate identification of `μ` with the product of `μ.toSphere` and the radial
measure, for an integrable function: the transported integrand is integrable for the product
measure, and integrates to `∫ f ∂μ`. -/
theorem integrable_and_integral_eq_integral_prod_toSphere (f : E → F)
    (hf : Integrable f μ) :
    Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) ∧
      ∫ x, f x ∂μ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set k := Module.finrank ℝ E - 1
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → F := fun p ↦ f ((p.2 : ℝ) • (p.1 : E))
  refine ⟨(integrable_iff_integrable_prod_toSphere f).1 hf, ?_⟩
  calc ∫ x, f x ∂μ = ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f,
          restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow k)) := by
        rw [← hmp.integral_comp hemb g]
        exact integral_congr_ae (ae_of_all _ fun x ↦
          (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm)

/-- **Integration in polar coordinates.** An integrable function on a finite-dimensional real
normed space is integrated by first integrating along each ray `r ↦ r • u`, against the radial
Jacobian `r ^ (d - 1)`, and then over the unit sphere against `μ.toSphere`. -/
theorem integral_eq_integral_toSphere_integral_Ioi (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ u : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun u ↦
    integral_volumeIoiPow (Module.finrank ℝ E - 1) fun r ↦ f (r • (u : E)))

/-- **Integration in polar coordinates, radial variable outermost.** An integrable function on a
finite-dimensional real normed space is integrated by first integrating over the sphere of radius
`r` (parametrized by the unit sphere against `μ.toSphere`), and then in `r` against the radial
Jacobian `r ^ (d - 1)`. -/
theorem integral_eq_integral_Ioi_integral_toSphere (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod_symm _ hint]
  exact integral_volumeIoiPow (Module.finrank ℝ E - 1)
    fun r ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere

omit [Nontrivial E] in
/-- The integral over the sphere of radius `r` about the origin, parametrized by the unit sphere,
of a function `g (r • u) u` of the point and of the direction depends continuously on
`r ∈ [a, R]`, `0 ≤ a`, when `g` is jointly continuous on
`(closedBall 0 R \ ball 0 a) ×ˢ sphere 0 1`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul_uncurry {g : E → E → F} {a R : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn (Function.uncurry g)
      ((closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, g (r • (u : E)) u ∂μ.toSphere)
      (Icc a R) := by
  obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : E) R).diff isOpen_ball).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hg
  have hmem : ∀ r ∈ Icc a R, ∀ u : sphere (0 : E) 1,
      (r • (u : E), (u : E)) ∈ (closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1 := by
    intro r hr u
    have hn : ‖r • (u : E)‖ = r := norm_smul_of_mem_sphere (ha.trans hr.1) u
    exact ⟨⟨mem_closedBall_zero_iff.2 (hn.trans_le hr.2),
      fun h ↦ (mem_ball_zero_iff.1 h).not_ge (hn.symm ▸ hr.1)⟩, u.property⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (integrable_const C) (ae_of_all _ fun u ↦ ?_)
  · exact (hg.comp_continuous ((continuous_const.smul continuous_subtypeVal).prodMk
      continuous_subtypeVal) (hmem r hr)).aestronglyMeasurable
  · exact ae_of_all _ fun u ↦ hC _ (hmem r hr u)
  · exact hg.comp ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      fun r hr ↦ hmem r hr u

omit [Nontrivial E] in
/-- The integral of `f` over the sphere of radius `r` about the origin, parametrized by the unit
sphere, depends continuously on `r ∈ [0, R]` when `f` is continuous on the closed ball of radius
`R`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul {f : E → F} {R : ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere) (Icc 0 R) :=
  ContinuousOn.integral_toSphere_smul_uncurry le_rfl (g := fun x _ ↦ f x)
    (hf.comp continuousOn_fst fun _ hp ↦ hp.1.1)

/-- **Integration over a ball in polar coordinates.** For `f` integrable on the ball
`ball 0 R`, the integral of `f` over `ball 0 R` is the integral over the radii `s ∈ (0, R)` of
the sphere integrals, against the radial Jacobian `s ^ (d - 1)`. -/
theorem setIntegral_ball_zero_eq_integral_Ioo {f : E → F} {R : ℝ}
    (hf : IntegrableOn f (ball (0 : E) R) μ) :
    ∫ x in ball (0 : E) R, f x ∂μ = ∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere := by
  have hint : Integrable ((ball (0 : E) R).indicator f) μ :=
    hf.integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball, integral_eq_integral_Ioi_integral_toSphere _ hint]
  -- The sphere integrals of the truncation: those of `f` below the radius `R`, zero above.
  have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, (ball (0 : E) R).indicator f (s • (θ : E)) ∂μ.toSphere =
        (Iio R).indicator (fun s ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) s := by
    intro s hs
    have hs : 0 < s := hs
    have hmem : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∈ ball (0 : E) R ↔ s < R := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hs.le θ]
    by_cases hsR : s < R
    · rw [indicator_of_mem (mem_Iio.mpr hsR)]
      simp_rw [indicator_of_mem ((hmem _).mpr hsR)]
    · rw [indicator_of_notMem (by simpa using hsR)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hsR)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

/-- The radial Jacobian integrates against the total surface measure to the measure of the ball:
`(∫ s in (0, R), s ^ (d - 1)) * μ.toSphere(S) = μ (ball 0 R)`. -/
theorem integral_Ioo_pow_mul_toSphere_real_univ {R : ℝ} :
    (∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1)) * μ.toSphere.real univ =
      μ.real (ball (0 : E) R) := by
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := μ) (f := fun _ : E ↦ (1 : ℝ)) (R := R)
    (integrableOn_const measure_ball_lt_top.ne)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h, ← integral_mul_const]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Along the ray through a point `u` of the unit sphere, the radially weighted integrand of the
radial fundamental theorem of calculus is the derivative of `r ↦ f (r • u)`, so its integral over
`(0, ∞)` is `-f 0`. -/
theorem integral_Ioi_ray_fderiv_apply_smul_eq_neg
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (u : sphere (0 : E) 1) :
    ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      (‖r • (u : E)‖ ^ (-(Module.finrank ℝ E : ℝ)) *
        fderiv ℝ f (r • (u : E)) (r • (u : E))) = -f 0 := by
  set d := Module.finrank ℝ E
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hu0 : (u : E) ≠ 0 := fun h ↦ by simp [h] at hu
  have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  have hd : 1 ≤ d := Module.finrank_pos
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r ↦ fderiv ℝ f (r • (u : E)) u)
    fun r (hr : 0 < r) ↦ ?_]
  · simpa only [zero_add] using hc.integral_Ioi_fderiv_apply_ray hf 0 hu0
  · have hpow : r ^ (d - 1) * r ^ (-(d : ℝ)) * r = 1 := by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hd, ← Real.rpow_natCast,
        ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, hpow, one_mul]

/-- **Radial fundamental theorem of calculus.** For a `C¹` function `f` with compact support on a
nontrivial finite-dimensional real normed space of dimension `d`,
`∫ ‖x‖ ^ (-d) * f' x x ∂μ = -(d * μ (ball 0 1)) * f 0`.

In the language of distributions, `div (x / ‖x‖ ^ d) = d μ(ball 0 1) δ₀`. -/
theorem integral_norm_rpow_neg_finrank_mul_fderiv_apply_self {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ x, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) * fderiv ℝ f x x ∂μ =
      -((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1)) * f 0 := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  -- The integrand is dominated by `‖x‖ ^ (1 - d) * ‖f' x‖`, a locally integrable singularity
  -- against a compactly supported continuous function.
  have hint : Integrable (fun x ↦ ‖x‖ ^ (-(d : ℝ)) * fderiv ℝ f x x) μ := by
    have hsing : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (1 - (d : ℝ))) μ := by
      refine locallyIntegrable_of_norm_le_rpow (μ := μ) hd (C := 1) (α := (d : ℝ) - 1)
        (by linarith) (ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, neg_sub]
      · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    refine (hsing.integrable_smul_right_of_hasCompactSupport hf'.norm
      (hc.fderiv ℝ).norm).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).mul
        (hf'.clm_apply continuous_id).aestronglyMeasurable
    · rcases eq_or_ne x 0 with rfl | hx
      · simp only [map_zero, mul_zero, norm_zero, smul_eq_mul]
        positivity
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hx'.ne', mul_assoc]
      gcongr
      rw [mul_comm]
      exact (fderiv ℝ f x).le_opNorm x
  rw [integral_eq_integral_toSphere_integral_Ioi _ hint]
  -- Along each ray, the weighted integrand is the derivative of `r ↦ f (r • u)`.
  have hray := integral_Ioi_ray_fderiv_apply_smul_eq_neg hf hc
  rw [integral_congr_ae (ae_of_all _ hray), integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ]
  ring

end TauCeti

namespace LinearIsometryEquiv

open MeasureTheory Metric Set
open scoped Pointwise

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

end Isometry

end LinearIsometryEquiv

namespace MeasureTheory.Measure

open Metric Set Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

end MeasureTheory.Measure

namespace MeasureTheory.Measure

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Measure Metric Set Module Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The radial derivative of ball integrals -/

section Radial

variable {μ : Measure E} [μ.IsAddHaarMeasure]

end Radial

end TauCeti
