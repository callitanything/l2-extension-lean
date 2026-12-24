-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/PseudoconvexDomain.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.Basic
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.CartanThullen
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import TauCeti.Analysis.Complex.Pseudoconvex

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Plurisubharmonic Hulls, Pseudoconvex Domains, and Domains of Holomorphy

Theory (under standard Lean axioms) of plurisubharmonic hulls (`Complex.pshHull`), plurisubharmonic
convexity
(`Complex.IsPshConvex`), pseudoconvex open sets (`Complex.IsPseudoconvex`), smooth strictly
plurisubharmonic exhaustions (`Complex.HasSmoothStrictlyPshExhaustion`), domains of holomorphy
(`Complex.IsDomainOfHolomorphy`), Euclidean balls (`Complex.euclideanBall`), the Cartan–Thullen
implication, and base cases in dimension one and on convex domains, balls, and polydiscs.

## Main declarations

* `Complex.pshHull`, `Complex.IsPshConvex`: hull, closure, comparison with `holomorphicHull`,
  intersection stability, and `≃L[ℂ]` invariance.
* `Complex.IsPseudoconvex`, `Complex.HasSmoothStrictlyPshExhaustion`: exhaustion-based
  pseudoconvexity, `HasSmoothStrictlyPshExhaustion → IsPseudoconvex → IsPshConvex`, finite
  intersections, and `≃L[ℂ]` invariance.
* `Complex.IsDomainOfHolomorphy`, `Complex.IsDomainOfHolomorphy.isHolomorphicallyConvex`:
  Hörmander domains of holomorphy, `≃L[ℂ]` invariance, and the (under standard Lean axioms)
  Cartan–Thullen implication.
* `Complex.euclideanBall` and base cases under standard Lean axioms (`univ`, boundary-distance
  exhaustion criterion,
  open subsets of `ℂ` and `Fin 1 → ℂ`, finite-dimensional convex open sets, balls, polydiscs,
  `[Nontrivial]` proper witnesses, and punctured-polydisc counterexamples).
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ContDiff Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

/-! ### Plurisubharmonic Hull and Plurisubharmonic Convexity -/

section PshHull
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **plurisubharmonic hull** of `K ⊆ V` in `Ω ⊆ V`: points `z ∈ Ω` at which every continuous
real-valued plurisubharmonic function on `Ω` inherits every real upper bound holding on `K`. -/
def pshHull (Ω K : Set V) : Set V :=
  {z ∈ Ω | ∀ u : V → ℝ, ContinuousOn u Ω →
    IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) Ω → ∀ c : ℝ, (∀ w ∈ K, u w ≤ c) → u z ≤ c}

/-- Membership characterization for the plurisubharmonic hull `Complex.pshHull`. -/
@[simp, grind =] theorem mem_pshHull_iff {Ω K : Set V} {z : V} : z ∈ pshHull Ω K ↔ z ∈ Ω ∧
    ∀ u : V → ℝ, ContinuousOn u Ω → IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) Ω →
      ∀ c : ℝ, (∀ w ∈ K, u w ≤ c) → u z ≤ c := Iff.rfl

/-- `pshHull Ω K` is contained in `Ω`. -/
theorem pshHull_subset (Ω K : Set V) : pshHull Ω K ⊆ Ω := fun _ hz ↦ hz.1

/-- When `K ⊆ Ω`, `K` is contained in `pshHull Ω K`. -/
theorem subset_pshHull {Ω K : Set V} (hK : K ⊆ Ω) : K ⊆ pshHull Ω K :=
  fun z hzK ↦ ⟨hK hzK, fun _ _ _ _ hc ↦ hc z hzK⟩

/-- The plurisubharmonic hull of the empty set is empty. -/
@[simp, grind =] theorem pshHull_empty (Ω : Set V) : pshHull Ω (∅ : Set V) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (hz.2 (fun _ ↦ 1) continuousOn_const (isPlurisubharmonicOn_coe_const 1 Ω) 0 (by simp)).not_gt
      zero_lt_one

/-- Taking the plurisubharmonic hull in a fixed `Ω` is idempotent. -/
@[simp, grind =] theorem pshHull_idem (Ω K : Set V) : pshHull Ω (pshHull Ω K) = pshHull Ω K :=
  Subset.antisymm
    (fun _ hz ↦ ⟨hz.1, fun u huc hup c hc ↦ hz.2 u huc hup c fun _ hw ↦ hw.2 u huc hup c hc⟩)
    (subset_pshHull (pshHull_subset Ω K))

/-- When `Ω ⊆ V` is open, `pshHull Ω K` is relatively closed in `Ω`. -/
theorem closure_pshHull_inter_eq {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    closure (pshHull Ω K) ∩ Ω = pshHull Ω K := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (pshHull_subset Ω K))
  rintro z ⟨hz_cl, hzΩ⟩
  refine ⟨hzΩ, fun u huc hup c hc ↦ ?_⟩
  have hne : (𝓝[pshHull Ω K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  exact le_of_tendsto ((huc.continuousAt (hΩ.mem_nhds hzΩ)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ pshHull Ω K) ↦ hw.2 u huc hup c hc)

private lemma isClosed_pshHull_of_closure_subset {Ω K : Set V} (hΩ : IsOpen Ω)
    (hcl : closure (pshHull Ω K) ⊆ Ω) : IsClosed (pshHull Ω K) :=
  closure_subset_iff_isClosed.mp
    ((subset_inter Subset.rfl hcl).trans_eq (closure_pshHull_inter_eq hΩ K))

/-- For open `Ω ⊆ V`, `pshHull Ω K` is contained in `holomorphicHull Ω K`. -/
theorem pshHull_subset_holomorphicHull {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    pshHull Ω K ⊆ holomorphicHull Ω K := fun _ hz ↦
  mem_holomorphicHull_iff.mpr ⟨hz.1, fun f hf c hc ↦
    hz.2 (fun w ↦ ‖f w‖) hf.continuousOn.norm
      (by simpa only [Real.rpow_one] using isPlurisubharmonicOn_norm_rpow hΩ hf zero_lt_one) c hc⟩

/-- A subset `Ω ⊆ V` is **plurisubharmonically convex** if `pshHull Ω K` is compact for every
compact subset `K ⊆ Ω`. -/
def IsPshConvex (Ω : Set V) : Prop :=
  ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (pshHull Ω K)

/-- Every holomorphically convex open subset of `V` is plurisubharmonically convex. -/
theorem IsHolomorphicallyConvex.isPshConvex {Ω : Set V} (hΩ : IsOpen Ω)
    (h : IsHolomorphicallyConvex Ω) : IsPshConvex Ω := fun K hKΩ hKc ↦ by
  have hhol := isHolomorphicallyConvex_iff.mp h hKΩ hKc
  have hsub := pshHull_subset_holomorphicHull hΩ K
  exact hhol.of_isClosed_subset (isClosed_pshHull_of_closure_subset hΩ
    ((hhol.isClosed.closure_subset_iff.mpr hsub).trans (holomorphicHull_subset Ω K))) hsub

end PshHull

section PshHullEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma preimage_symm_eq_image (e : V ≃L[ℂ] W) (s : Set V) :
    (e.symm : W →L[ℂ] V) ⁻¹' s = e '' s := by
  ext w
  exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩, fun ⟨_, hv, h⟩ ↦ h ▸ by simpa using hv⟩

end PshHullEquiv

/-! ### Pseudoconvex Open Sets and Smooth Strictly Plurisubharmonic Exhaustions -/

section Pseudoconvex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A subset `Ω ⊆ V` is **pseudoconvex** if it is open and admits a continuous real-valued
plurisubharmonic exhaustion function `ψ : V → ℝ` whose sublevel sets `{z ∈ Ω | ψ z ≤ c}` are
compact for every `c : ℝ`. -/
def IsPseudoconvex (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∃ ψ : V → ℝ, ContinuousOn ψ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω ∧
    ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}

/-- Characterization of `Complex.IsPseudoconvex` via continuous plurisubharmonic exhaustions. -/
@[simp, grind =] theorem isPseudoconvex_iff {Ω : Set V} : IsPseudoconvex Ω ↔ IsOpen Ω ∧
    ∃ ψ : V → ℝ, ContinuousOn ψ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c} := Iff.rfl

/-- Every pseudoconvex set is open. -/
theorem IsPseudoconvex.isOpen {Ω : Set V} (hΩ : IsPseudoconvex Ω) : IsOpen Ω := hΩ.1

/-- Every pseudoconvex open set is plurisubharmonically convex. -/
theorem IsPseudoconvex.isPshConvex {Ω : Set V} (hΩ : IsPseudoconvex Ω) : IsPshConvex Ω := by
  obtain ⟨hopen, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := hΩ
  intro K hKΩ hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [pshHull_empty]; exact isCompact_empty
  · obtain ⟨w₀, _, hw₀_max⟩ := hKc.exists_isMaxOn hKne (hψ_cont.mono hKΩ)
    have hsub : pshHull Ω K ⊆ {z ∈ Ω | ψ z ≤ ψ w₀} := fun z hz ↦
      ⟨hz.1, hz.2 ψ hψ_cont hψ_psh (ψ w₀) fun w hw ↦ hw₀_max hw⟩
    have hcpct := hψ_exh (ψ w₀)
    exact hcpct.of_isClosed_subset (isClosed_pshHull_of_closure_subset hopen
      ((hcpct.isClosed.closure_subset_iff.mpr hsub).trans fun _ hz ↦ hz.1)) hsub

/-- A subset `Ω ⊆ V` **has a smooth strictly plurisubharmonic exhaustion** if it is open and
admits a `C^∞` function `ψ : V → ℝ` on `Ω` that is strictly plurisubharmonic at every point of `Ω`
(`TauCeti.IsStrictlyPlurisubharmonicAt`) and has compact sublevel sets `{z ∈ Ω | ψ z ≤ c}`. -/
def HasSmoothStrictlyPshExhaustion (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∃ ψ : V → ℝ, ContDiffOn ℝ ∞ ψ Ω ∧
    (∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) ∧ ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}

/-- Characterization of `Complex.HasSmoothStrictlyPshExhaustion` via `C^∞` strictly
plurisubharmonic exhaustions. -/
@[simp, grind =] theorem hasSmoothStrictlyPshExhaustion_iff {Ω : Set V} :
    HasSmoothStrictlyPshExhaustion Ω ↔ IsOpen Ω ∧ ∃ ψ : V → ℝ, ContDiffOn ℝ ∞ ψ Ω ∧
      (∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c} := Iff.rfl

/-- Every set admitting a smooth strictly plurisubharmonic exhaustion is open. -/
theorem HasSmoothStrictlyPshExhaustion.isOpen {Ω : Set V}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) : IsOpen Ω := hΩ.1

/-- Every open set admitting a smooth strictly plurisubharmonic exhaustion is pseudoconvex. -/
theorem HasSmoothStrictlyPshExhaustion.isPseudoconvex {Ω : Set V}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) : IsPseudoconvex Ω := by
  obtain ⟨hopen, ψ, hψ_smooth, hψ_strict, hψ_exh⟩ := hΩ
  exact ⟨hopen, ψ, hψ_smooth.continuousOn,
    isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hopen (hψ_smooth.of_le (by simp))
      hψ_strict, hψ_exh⟩

/-- The empty set admits a smooth strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_empty : HasSmoothStrictlyPshExhaustion (∅ : Set V) :=
  ⟨isOpen_empty, fun _ ↦ 0, contDiffOn_empty, fun _ hz ↦ False.elim hz, fun _ ↦ by simp⟩
end Pseudoconvex

section PseudoconvexEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma sublevel_image_continuousLinearEquiv (e : V ≃L[ℂ] W) (Ω : Set V) (ψ : V → ℝ)
    (c : ℝ) : {w ∈ e '' Ω | ψ (e.symm w) ≤ c} = e '' {z ∈ Ω | ψ z ≤ c} := by
  ext w; constructor
  · rintro ⟨⟨z, hzΩ, rfl⟩, hle⟩; exact ⟨z, ⟨hzΩ, by simpa using hle⟩, rfl⟩
  · rintro ⟨z, ⟨hzΩ, hle⟩, rfl⟩; exact ⟨⟨z, hzΩ, rfl⟩, by simpa using hle⟩

private lemma IsPseudoconvex.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsPseudoconvex Ω) : IsPseudoconvex (e '' Ω) := by
  obtain ⟨hopen, ψ, hcont, hpsh, hexh⟩ := hΩ
  refine ⟨e.toHomeomorph.isOpenMap Ω hopen, ψ ∘ e.symm,
    hcont.comp e.symm.continuous.continuousOn fun _ ⟨_, hz, h⟩ ↦ h ▸ by simpa using hz,
    by rw [← preimage_symm_eq_image e Ω]; exact hpsh.comp_continuousLinearMap (e.symm : W →L[ℂ] V),
    fun c ↦ ?_⟩
  change IsCompact {w ∈ e '' Ω | ψ (e.symm w) ≤ c}
  rw [sublevel_image_continuousLinearEquiv]; exact (hexh c).image e.continuous

/-- Invariance of `Complex.IsPseudoconvex` under a continuous `ℂ`-linear equivalence. -/
theorem isPseudoconvex_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsPseudoconvex (e '' Ω) ↔ IsPseudoconvex Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

private lemma HasSmoothStrictlyPshExhaustion.image_continuousLinearEquiv (e : V ≃L[ℂ] W)
    {Ω : Set V} (hΩ : HasSmoothStrictlyPshExhaustion Ω) :
    HasSmoothStrictlyPshExhaustion (e '' Ω) := by
  obtain ⟨hopen, ψ, hsmooth, hstrict, hexh⟩ := hΩ
  refine ⟨e.toHomeomorph.isOpenMap Ω hopen, ψ ∘ e.symm,
    hsmooth.comp ((e.symm.contDiff (n := ∞)).restrict_scalars ℝ).contDiffOn
      (fun _ ⟨_, hz, h⟩ ↦ h ▸ by simpa using hz),
    fun _ ⟨z, hzΩ, h⟩ ↦ ?_, fun c ↦ ?_⟩
  · subst h
    have hψ2 : ContDiffAt ℝ 2 ψ (e.symm (e z)) := by
      simpa using (hsmooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (hopen.mem_nhds hzΩ)
    have hst : TauCeti.IsStrictlyPlurisubharmonicAt ψ (e.symm (e z)) := by simpa using hstrict z hzΩ
    exact hst.comp hψ2 (e.symm.contDiff (n := 2)).contDiffAt
      (by rw [e.symm.fderiv]; exact e.symm.injective)
  · change IsCompact {w ∈ e '' Ω | ψ (e.symm w) ≤ c}
    rw [sublevel_image_continuousLinearEquiv]; exact (hexh c).image e.continuous

/-- Invariance of `Complex.HasSmoothStrictlyPshExhaustion` under a continuous `ℂ`-linear
equivalence. -/
theorem hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    HasSmoothStrictlyPshExhaustion (e '' Ω) ↔ HasSmoothStrictlyPshExhaustion Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩
end PseudoconvexEquiv

/-! ### Domains of Holomorphy and the Cartan–Thullen Implication -/

section DomainOfHolomorphy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A subset `Ω ⊆ V` is a **domain of holomorphy** (Hörmander's definition) if it is open and for
every pair of open sets `U₁, U₂ ⊆ V` with `U₁` nonempty, `U₁ ⊆ Ω ∩ U₂`, `U₂` connected, and
`¬ U₂ ⊆ Ω`, there exists a holomorphic function `f : V → ℂ` on `Ω` admitting no holomorphic
function `g : V → ℂ` on `U₂` agreeing with `f` on `U₁`. -/
def IsDomainOfHolomorphy (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ →
    IsConnected U₂ → ¬ U₂ ⊆ Ω →
    ∃ f : V → ℂ, DifferentiableOn ℂ f Ω ∧ ∀ g : V → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁

/-- Characterization of `Complex.IsDomainOfHolomorphy` via non-extendability across every
protruding connected open set. -/
@[simp, grind =] theorem isDomainOfHolomorphy_iff {Ω : Set V} : IsDomainOfHolomorphy Ω ↔
    IsOpen Ω ∧ ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ →
      IsConnected U₂ → ¬ U₂ ⊆ Ω → ∃ f : V → ℂ, DifferentiableOn ℂ f Ω ∧
        ∀ g : V → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁ := Iff.rfl

/-- Every domain of holomorphy is open. -/
theorem IsDomainOfHolomorphy.isOpen {Ω : Set V} (hΩ : IsDomainOfHolomorphy Ω) : IsOpen Ω := hΩ.1

/-- The empty set is vacuously a domain of holomorphy. -/
theorem isDomainOfHolomorphy_empty : IsDomainOfHolomorphy (∅ : Set V) :=
  ⟨isOpen_empty, fun _ _ _ _ ⟨_, hz⟩ hsub _ _ ↦ False.elim (hsub hz).1⟩

/-- The full ambient space `Set.univ` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_univ : IsDomainOfHolomorphy (univ : Set V) :=
  ⟨isOpen_univ, fun _ U₂ _ _ _ _ _ hnot ↦ False.elim (hnot (subset_univ U₂))⟩
end DomainOfHolomorphy

section DomainOfHolomorphyEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma IsDomainOfHolomorphy.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsDomainOfHolomorphy Ω) : IsDomainOfHolomorphy (e '' Ω) := by
  refine ⟨e.toHomeomorph.isOpenMap Ω hΩ.1, fun U₁ U₂ hU₁ hU₂ hne hsub hconn hnot ↦ ?_⟩
  obtain ⟨f, hf, hnoext⟩ := hΩ.2 (e.symm '' U₁) (e.symm '' U₂)
    (e.symm.toHomeomorph.isOpenMap U₁ hU₁) (e.symm.toHomeomorph.isOpenMap U₂ hU₂)
    (hne.image e.symm)
    (by rintro _ ⟨w, hw, rfl⟩; obtain ⟨⟨_, hxΩ, hx⟩, hw₂⟩ := hsub hw
        exact ⟨by simpa [← hx] using hxΩ, ⟨w, hw₂, rfl⟩⟩)
    (hconn.image e.symm e.symm.continuous.continuousOn)
    (fun h ↦ hnot fun w hw ↦ ⟨e.symm w, h ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩)
  refine ⟨f ∘ e.symm,
    hf.comp e.symm.differentiable.differentiableOn fun _ ⟨_, hx, h⟩ ↦ h ▸ by simpa using hx,
    fun g hg heq ↦ hnoext (g ∘ e)
      (hg.comp e.differentiable.differentiableOn fun _ ⟨_, hw, h⟩ ↦ h ▸ by simpa using hw)
      fun _ ⟨w, hw, h⟩ ↦ h ▸ by simpa only [Function.comp_apply, e.apply_symm_apply] using heq hw⟩

/-- Invariance of `Complex.IsDomainOfHolomorphy` under a continuous `ℂ`-linear equivalence. -/
theorem isDomainOfHolomorphy_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsDomainOfHolomorphy (e '' Ω) ↔ IsDomainOfHolomorphy Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩
end DomainOfHolomorphyEquiv

section CartanThullenImplication

private lemma isHolomorphicallyConvex_of_isDomainOfHolomorphy_fin {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsDomainOfHolomorphy Ω) : IsHolomorphicallyConvex Ω := by
  by_cases huniv : Ω = univ
  · subst huniv; exact isHolomorphicallyConvex_univ
  · rw [isHolomorphicallyConvex_iff_exists_pos_le_infDist hΩ.isOpen huniv]
    have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr huniv
    intro K hKΩ hKc hKne
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := hKc.exists_isMinOn hKne (continuous_infDist_pt Ωᶜ).continuousOn
    have hδ₀_pos : 0 < infDist w₀ Ωᶜ :=
      (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr (hKΩ hw₀K))
    let δ : ℝ := infDist w₀ Ωᶜ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) δ) ⊆ Ω := fun w hw u hu ↦ by
      have hdist : dist u w ≤ δ :=
        (dist_pi_le_iff hδ_pos.le).mpr fun j ↦ mem_closedBall.mp (hu j trivial)
      by_contra huΩ
      have hle : infDist w Ωᶜ ≤ dist u w := by
        rw [dist_comm]; exact infDist_le_dist_of_mem (mem_compl huΩ)
      have hw₀_le : infDist w₀ Ωᶜ ≤ infDist w Ωᶜ := hw₀_min hw
      linarith [show δ = infDist w₀ Ωᶜ / 2 from rfl]
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp_compl, hzp⟩ := (infDist_lt_iff hcompl_ne).mp hlt
    obtain ⟨ε₀, hε₀_pos, hball_Ω⟩ :=
      Metric.isOpen_iff.mp hΩ.isOpen z (mem_holomorphicHull_iff.mp hz).1
    let ε : ℝ := min ε₀ δ; have hε_pos : 0 < ε := lt_min hε₀_pos hδ_pos
    have hU₁_sub : ball z ε ⊆ Ω ∩ ball z δ := fun u hu ↦
      ⟨hball_Ω (ball_subset_ball (min_le_left _ _) hu), ball_subset_ball (min_le_right _ _) hu⟩
    obtain ⟨f, hf, hnoext⟩ := hΩ.2 (ball z ε) (ball z δ) isOpen_ball isOpen_ball
      ⟨z, mem_ball_self hε_pos⟩ hU₁_sub ((convex_ball z δ).isConnected ⟨z, mem_ball_self hδ_pos⟩)
      (fun h ↦ hp_compl (h (by simpa [dist_comm] using hzp)))
    obtain ⟨_, _, _, hg_an, hg_diff, hgerm⟩ :=
      cartan_thullen_simultaneous_taylor hΩ.isOpen hKc (R := fun _ ↦ δ) (fun _ ↦ hδ_pos) hΔ hz hf
    rw [← ball_pi z hδ_pos] at hg_an hg_diff
    exact hnoext _ hg_diff
      ((hg_an.mono (ball_subset_ball (min_le_right _ _))).eqOn_of_preconnected_of_eventuallyEq
        ((hf.mono (hU₁_sub.trans inter_subset_left)).analyticOnNhd_of_finiteDimensional isOpen_ball)
        (convex_ball z ε).isPreconnected (mem_ball_self hε_pos) hgerm).symm

/-- **standard Lean axioms Cartan–Thullen implication**: on `ι → ℂ` (`ι` finite), every domain
of holomorphy is
holomorphically convex. -/
theorem IsDomainOfHolomorphy.isHolomorphicallyConvex {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsDomainOfHolomorphy Ω) : IsHolomorphicallyConvex Ω := by
  let e : (ι → ℂ) ≃L[ℂ] (Fin (Fintype.card ι) → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (Fintype.equivFin ι)
  rw [← isHolomorphicallyConvex_image_continuousLinearEquiv e]
  exact isHolomorphicallyConvex_of_isDomainOfHolomorphy_fin
    ((isDomainOfHolomorphy_image_continuousLinearEquiv e).mpr hΩ)

end CartanThullenImplication

/-! ### Euclidean Balls, Exhaustion Criterion, and Base Cases (under standard Lean axioms) -/

section EuclideanBallAndBaseCases

private lemma norm_sq_le_sum_norm_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖z‖ ^ 2 ≤ ∑ j : ι, ‖z j‖ ^ 2 := by
  have hsum : 0 ≤ ∑ j : ι, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖z‖ ≤ Real.sqrt (∑ j : ι, ‖z j‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ j)))
  exact (sq_le_sq' (by linarith [norm_nonneg z]) hle).trans_eq (Real.sq_sqrt hsum)

private lemma hasSmoothStrictlyPshExhaustion_univ_pi {ι : Type*} [Fintype ι] :
    HasSmoothStrictlyPshExhaustion (univ : Set (ι → ℂ)) := by
  refine ⟨isOpen_univ, bargmannFockWeight 1, (contDiff_bargmannFockWeight 1).contDiffOn,
    fun z _ ↦ TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
      rw [re_leviForm_bargmannFockWeight_self, one_mul]
      exact (pow_pos (norm_pos_iff.mpr hv) 2).trans_le (norm_sq_le_sum_norm_sq v),
    fun c ↦ ?_⟩
  rw [show {z : ι → ℂ | z ∈ univ ∧ bargmannFockWeight 1 z ≤ c} =
      bargmannFockWeight 1 ⁻¹' Iic c by ext z; simp]
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (contDiff_bargmannFockWeight (n := 0) 1).continuous)
    ((isBounded_closedBall (x := (0 : ι → ℂ)) (r := max 1 c)).subset fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ c :=
        (norm_sq_le_sum_norm_sq z).trans (by simpa [bargmannFockWeight_def] using hz)
      by_cases h1 : ‖z‖ ≤ 1
      · exact h1.trans (le_max_left 1 c)
      · exact (by nlinarith : ‖z‖ ≤ c).trans (le_max_right 1 c))

/-- `Set.univ` in any finite-dimensional complex normed space (including `ι → ℂ`, `ℂ`, and
`EuclideanSpace ℂ (Fin n)`) admits a smooth strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : HasSmoothStrictlyPshExhaustion (univ : Set V) := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  rw [← hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv e,
    image_univ_of_surjective e.surjective]
  exact hasSmoothStrictlyPshExhaustion_univ_pi

private lemma isDomainOfHolomorphy_of_exists_sep {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ω : Set V} (hΩ : IsOpen Ω)
    (hsep : ∀ p ∉ Ω, ∃ ℓ : StrongDual ℂ V, ∀ z ∈ Ω, ℓ z - ℓ p ≠ 0) :
    IsDomainOfHolomorphy Ω := by
  refine ⟨hΩ, fun U₁ U₂ hU₁ hU₂ ⟨z₀, hz₀⟩ hsub hconn hnot ↦ ?_⟩
  obtain ⟨p, hpU₂, hpΩ⟩ := not_subset.mp hnot
  obtain ⟨ℓ, hℓ_ne⟩ := hsep p hpΩ
  refine ⟨fun z ↦ (ℓ z - ℓ p)⁻¹,
    (ℓ.differentiable.sub_const (ℓ p)).differentiableOn.inv hℓ_ne, fun g hg heq ↦ ?_⟩
  let h : V → ℂ := fun z ↦ (ℓ z - ℓ p) * g z - 1
  have hh_an : AnalyticOnNhd ℂ h U₂ :=
    (((ℓ.differentiable.sub_const (ℓ p)).differentiableOn.mul hg).sub
      (differentiableOn_const 1)).analyticOnNhd_of_finiteDimensional hU₂
  have hh_ev : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU₁.mem_nhds hz₀] with z hz
    simp only [h, Pi.zero_apply, ← heq hz, mul_inv_cancel₀ (hℓ_ne z (hsub hz).1), sub_self]
  have hp0 := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn.isPreconnected (hsub hz₀).2 hh_ev hpU₂
  simp [h] at hp0

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `ℂ` is a domain
of holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_complex {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsDomainOfHolomorphy Ω :=
  isDomainOfHolomorphy_of_exists_sep hΩ fun p hp ↦
    ⟨ContinuousLinearMap.id ℂ ℂ, fun z hz h0 ↦ hp ((show z = p from sub_eq_zero.mp h0) ▸ hz)⟩

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `Fin 1 → ℂ` is a
domain of
holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_fin_one {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsDomainOfHolomorphy Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  rw [← isDomainOfHolomorphy_image_continuousLinearEquiv e]
  exact isDomainOfHolomorphy_of_isOpen_complex (e.toHomeomorph.isOpenMap Ω hΩ)

/-! ### Non-Vacuity and Punctured-Polydisc Counterexamples -/

end EuclideanBallAndBaseCases

end Complex
