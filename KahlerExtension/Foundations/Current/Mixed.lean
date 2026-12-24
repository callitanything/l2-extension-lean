module

public import KahlerExtension.Foundations.Current.OpenPairs

/-!
# Mixed real three-forms and the complex two-plane test

The trilinear form in Lemma 6.2 has bidegrees (2,1) and (1,2).
The last equality expresses this property in real coordinates. It
rules out the (3,0) and (0,3) parts invisible to two-plane tests.
-/

@[expose] public section

noncomputable section

open Set Complex Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E → E → E → ℝ}

/-- Real trilinearity, alternation and the mixed-type identity. -/
def IsMixedTest (T : E → E → E → ℝ) : Prop :=
  (∀ a b c d, T (a + b) c d = T a c d + T b c d) ∧
  (∀ (s : ℝ) a b c, T (s • a) b c = s * T a b c) ∧
  (∀ a b c, T b a c = -T a b c) ∧
  (∀ a b c, T b c a = T a b c) ∧
  ∀ a b c, T (I • a) (I • b) c + T (I • b) (I • c) a + T (I • c) (I • a) b = T a b c

/-- A mixed test that vanishes on all triples `a`, `ia`, `b` is zero. -/
theorem IsMixedTest.vanish (h : IsMixedTest T)
    (hp : ∀ a b, T a (I • a) b = 0) : ∀ a b c, T a b c = 0 := by
  obtain ⟨hadd, hsmul, hswap, hcycle, hmixed⟩ := h
  have hneg (a b c : E) : T (-a) b c = -T a b c := by
    have hh := hsmul (-1) a b c
    simpa using hh
  have hadd₂ (a b c d : E) : T a (b + c) d = T a b d + T a c d := by
    have hh := hadd b c a d
    rw [hswap a (b + c) d, hswap a b d, hswap a c d] at hh
    linarith
  have hneg₂ (a b c : E) : T a (-b) c = -T a b c := by
    rw [hswap (-b) a c, hneg, hswap]
    ring
  have hI2 (b : E) : I • (I • b) = -b := by
    rw [← mul_smul, I_mul_I]
    simp
  have hpair (a b c : E) : T (I • a) (I • b) c = -T a b c := by
    have hh := hp (a + I • b) c
    rw [smul_add, hI2, hadd, hadd₂, hadd₂, hneg₂] at hh
    have h0 := hp a c
    have h1 := hp (I • b) c
    rw [hI2] at h1
    rw [hneg₂] at h1
    simp only [hneg₂] at hh
    have hswap' := hswap (I • a) (I • b) c
    linarith
  intro a b c
  have hh := hmixed a b c
  simp only [hpair] at hh
  have hc1 := hcycle a b c
  have hc2 := hcycle b c a
  linarith

end KahlerExtension
