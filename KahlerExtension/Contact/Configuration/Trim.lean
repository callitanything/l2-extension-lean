module

public import KahlerExtension.Contact.Configuration.UniformPlanes

/-!
# Choosing a ball of contact

Choose the radius only after the upper contact and the
uniform positivity neighborhood have both been constructed in
Lemma 5.6.
-/

public section

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u : E → ℝ} {p w v : E}

/-- Let u be smooth near `p` with u ≤ 0 at the points outside `G` near `p`, and with positive Levi
form at `p` in every direction a w + b v with (a, b) ≠ 0. Then every neighborhood `U` of `p`
contains a closed ball about `p` near which u is smooth, on whose sphere u ≤ 0 outside `G`, and on
which an open family of two-planes has a common positive Levi bound. -/
theorem trim_contact {U G : Set E} (hp : U ∈ 𝓝 p)
    (hu : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z ∧ (z ∉ G → u z ≤ 0))
    (hs : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 0 < leviValue u p (a • w + b • v)) :
    ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ U ∧
      (∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) ∧
      (∀ z ∈ sphere p r, z ∉ G → u z ≤ 0) ∧
      HasPositivePlanes u (closedBall p r) := by
  have h2 : ContDiffAt ℝ 2 u p := (hu.self_of_nhds.1).of_le (by simp)
  obtain ⟨V, hV, hplanes⟩ := positive_planes_near h2 hs
  have hlocal : ∀ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y := by
    filter_upwards [hu.eventually_nhds] with z hz
    filter_upwards [hz] with y hy
    exact hy.1
  have hall : U ∩ V ∩ {z | (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) ∧
      (z ∉ G → u z ≤ 0)} ∈ 𝓝 p := by
    filter_upwards [hp, hV, hlocal, hu] with z hzU hzV hzlocal hzu
    exact ⟨⟨hzU, hzV⟩, hzlocal, hzu.2⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hrsub hz).1.1
  · intro z hz
    exact (hrsub hz).2.1
  · intro z hz hzG
    exact (hrsub (sphere_subset_closedBall hz)).2.2 hzG
  · obtain ⟨c, hc, W, hW, hne, hbound⟩ := hplanes
    refine ⟨c, hc, W, hW, hne, ?_⟩
    intro f hf
    obtain ⟨P, hdim, hf1, hf2, hpbound⟩ := hbound f hf
    refine ⟨P, hdim, hf1, hf2, ?_⟩
    intro z hz t ht
    exact hpbound z (hrsub hz).1.2 t ht

end KahlerExtension
