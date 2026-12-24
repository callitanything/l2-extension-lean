module

public import KahlerExtension.Foundations.Current.RealIdentities

/-!
# The cyclic integrand of the closedness test

In Lemma 6.2 consider a three-form given by a covector wedged with
a real form of type (1,1). Testing it on (v,iv,w) gives a function
quadratic in v and linear in w.
-/

@[expose] public section

noncomputable section

open Set Complex Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Evaluation of a covector wedged with the real two-form. -/
def cyclicValue (ℓ : E →L[ℝ] ℝ) (T : E →L[ℂ] E) (a b c : E) : ℝ :=
  ℓ a * realTwoForm T b c + ℓ b * realTwoForm T c a + ℓ c * realTwoForm T a b

variable (ℓ : E →L[ℝ] ℝ) (T : E →L[ℂ] E)

/-- The integrand of the closedness test is additive in the first vector. -/
theorem cyclicValue_add_left (a b c d : E) :
    cyclicValue ℓ T (a + b) c d = cyclicValue ℓ T a c d + cyclicValue ℓ T b c d := by
  have hadd : realTwoForm T d (a + b) = realTwoForm T d a + realTwoForm T d b := by
    rw [realTwoForm_swap T (a + b) d, realTwoForm_add_left,
      realTwoForm_swap T d a, realTwoForm_swap T d b]
    ring
  simp only [cyclicValue, map_add, realTwoForm_add_left, hadd]
  ring

/-- The integrand of the closedness test is homogeneous for real scalars in the first vector. -/
theorem cyclicValue_smul_left (r : ℝ) (a b c : E) :
    cyclicValue ℓ T (r • a) b c = r * cyclicValue ℓ T a b c := by
  have hsmul : realTwoForm T c (r • a) = r * realTwoForm T c a := by
    rw [realTwoForm_swap T (r • a) c, realTwoForm_smul_left, realTwoForm_swap T c a]
    ring
  simp only [cyclicValue, map_smul, realTwoForm_smul_left, hsmul, smul_eq_mul]
  ring

/-- Exchanging the first two vectors changes the sign of the integrand of the closedness test. -/
theorem cyclicValue_swap (a b c : E) :
    cyclicValue ℓ T b a c = -cyclicValue ℓ T a b c := by
  unfold cyclicValue
  rw [realTwoForm_swap T b c, realTwoForm_swap T c a, realTwoForm_swap T a b]
  ring

/-- The integrand of the closedness test is invariant under cyclic permutation of the vectors. -/
theorem cyclicValue_rotate (a b c : E) :
    cyclicValue ℓ T b c a = cyclicValue ℓ T a b c := by
  unfold cyclicValue
  ring

/-- The integrand of the closedness test satisfies the identity that expresses the absence of
components of types (3,0) and (0,3), the last condition in `IsMixedTest`. -/
theorem cyclicValue_mixed (a b c : E) :
    cyclicValue ℓ T (I • a) (I • b) c + cyclicValue ℓ T (I • b) (I • c) a +
      cyclicValue ℓ T (I • c) (I • a) b = cyclicValue ℓ T a b c := by
  unfold cyclicValue realTwoForm
  simp [map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]
  ring

end KahlerExtension
