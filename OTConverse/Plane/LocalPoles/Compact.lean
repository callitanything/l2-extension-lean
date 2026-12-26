module

public import OTConverse.Plane.Obstruction
public import KahlerExtension.Foundations.Weak.Weyl
public import OTConverse.Plane.LocalPoles.Cutoff
public import OTConverse.Plane.Removal.WeakCR

/-!
# Polar compact sets from local weak removal

The first step converts weak removability to holomorphic continuation and then uses
`polar_of_continuation`. For a local pole function, the small-energy cutoffs provide the
required weak removability.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

/-- If extension by zero across a compact planar set satisfies the weak Cauchy–Riemann equation
for all square-integrable data, the compact set is polar. -/
theorem compact_polar_of_weak_removal {V K : Set ℂ}
    (hV : IsOpen V) (hc : IsConnected V) (hb : Bornology.IsBounded V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hne : (V \ K).Nonempty)
    (hweak : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (V ∩ Kᶜ) →
      SquareIntegrableUpTo (complexVolume ℂ) Kᶜ V f →
      WeakCR (complexVolume ℂ) V ((V ∩ Kᶜ).indicator f)) :
    IsPluripolar K := by
  let U := V \ K
  have hU : IsOpen U := hV.sdiff hK.isClosed
  have hUV : U ⊆ V := sdiff_subset
  have hdisj : Disjoint K U := by
    apply disjoint_left.mpr
    intro x hxK hxU
    exact hxU.2 hxK
  apply polar_of_continuation hU (hb.subset hUV) hV hc hU hne Subset.rfl hUV hK hKV hdisj
  intro f hf hfi
  have hi : SquareIntegrableUpTo (complexVolume ℂ) Kᶜ V f := by
    intro A hA hAV
    have hsub : A ∩ Kᶜ ⊆ U := by
      intro z hz
      exact ⟨hAV hz.1, hz.2⟩
    have hh := weightedIntegral_mono_set (μ := complexVolume ℂ) (f := f) (φ := fun _ => 0) hsub
    have hlt : weightedIntegral (complexVolume ℂ) (A ∩ Kᶜ) f (fun _ => 0) < ∞ :=
      lt_of_le_of_lt hh hfi
    simpa [weightedIntegral, weightedDensity] using hlt
  have hf' : DifferentiableOn ℂ f (V ∩ Kᶜ) := by simpa [U, sdiff_eq] using hf
  obtain ⟨F, hF, hEq⟩ := (hweak f hf' hi).holomorphic_representative hV
  refine ⟨F, hF, ?_⟩
  have hrest : (V ∩ Kᶜ).indicator f =ᵐ[(complexVolume ℂ).restrict (V ∩ Kᶜ)] F :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hEq
  have hrest' : f =ᵐ[(complexVolume ℂ).restrict (V ∩ Kᶜ)] F := by
    filter_upwards [hrest, ae_restrict_mem (hV.inter hK.isClosed.isOpen_compl).measurableSet] with x hx hmem
    simpa [hmem] using hx
  have heq := (Measure.eqOn_open_of_ae_eq hrest' (hV.inter hK.isClosed.isOpen_compl)
    hf'.continuousOn (hF.mono inter_subset_left).continuousOn).symm
  simpa [U, sdiff_eq] using heq

/-- A compact pole set inside a bounded connected open set is globally polar if a bounded
local witness is defined on a connected neighborhood. -/
theorem compact_polar_of_local_pole {U V K : Set ℂ} {ψ : ℂ → EReal} {M : ℝ}
    (hU : IsOpen U) (hcU : IsConnected U) (hψ : IsPSHOn ψ U)
    (hfin : ∃ y ∈ U, ψ y ≠ ⊥) (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    (hV : IsOpen V) (hcV : IsConnected V) (hb : Bornology.IsBounded V) (hVU : V ⊆ U)
    (hK : IsCompact K) (hKV : K ⊆ V) (hp : ∀ z ∈ K, ψ z = ⊥)
    (hne : (V \ K).Nonempty) : IsPluripolar K := by
  apply compact_polar_of_weak_removal hV hcV hb hK hKV hne
  have hcut : HasRemovalCutoffs Kᶜ V := by
    intro L S hL hS hLS hLK hSV η hη hηc hη0 hηS
    have hLK' : L ⊆ K := by
      intro z hz
      have hh := hLK hz
      simpa using hh.2
    exact local_pole_small_energy_cutoffs hU hcU hψ hfin hM hL hS hLS (hSV.trans hVU)
      (fun z hz => hp z (hLK' hz)) hη hηc hη0 hηS
  intro f hf hi
  exact weakCR_of_removal_cutoffs hK.isClosed.isOpen_compl hV hcut hf hi

end OTConverse
