module

public import KahlerExtension.Foundations.Current.Mixed

/-!
# Two-plane detection of ambient closedness

Lemma 6.2, the algebraic passage from tests on a nonempty open
family of complex two-plane frames to the full ambient test.
-/

public section

noncomputable section

open Set Complex Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E → E → E → ℝ}

/-- A mixed test `T` is zero if `T a (ia) b = 0` for all pairs (a, b) in a nonempty open set. -/
theorem IsMixedTest.vanish_open (h : IsMixedTest T) {U : Set (E × E)}
    (ho : IsOpen U) (hne : U.Nonempty) (hu : ∀ p ∈ U, T p.1 (I • p.1) p.2 = 0) :
    ∀ a b c, T a b c = 0 := by
  have hv := h.vanish
  obtain ⟨hadd, hsmul, hswap, hcycle, hmixed⟩ := h
  have hadd₂ (a b c d : E) : T a (b + c) d = T a b d + T a c d := by
    have hh := hadd b c a d
    rw [hswap a (b + c) d, hswap a b d, hswap a c d] at hh
    linarith
  have hsmul₂ (s : ℝ) (a b c : E) : T a (s • b) c = s * T a b c := by
    have hh := hsmul s b a c
    rw [hswap a (s • b) c, hswap a b c] at hh
    linarith
  have hadd₃ (a b c d : E) : T a b (c + d) = T a b c + T a b d := by
    rw [hcycle (c + d) a b, hadd, ← hcycle c a b, ← hcycle d a b]
  have hsmul₃ (s : ℝ) (a b c : E) : T a b (s • c) = s * T a b c := by
    rw [hcycle (s • c) a b, hsmul, ← hcycle c a b]
  apply hv
  apply vanish_open_pairs ho hne hu
  · intro a b w s
    have hcomm : I • (s • b) = s • (I • b) := smul_comm I s b
    have hneg : I • (a - s • b) = I • a - s • (I • b) := by simp [smul_sub, hcomm]
    have hpos : I • (a + s • b) = I • a + s • (I • b) := by simp [smul_add, hcomm]
    rw [hpos, hneg]
    simp only [sub_eq_add_neg, hadd, hadd₂]
    simp only [show ∀ x : E, -x = (-1 : ℝ) • x by intro x; simp, hsmul, hsmul₂]
    ring
  · intro a b w s
    rw [hadd₃, hsmul₃]

end KahlerExtension
