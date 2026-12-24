/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/RCLike/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Linarith

/-!
# Elementary norm estimates in normed spaces over `ℝ` or `ℂ`

In a normed space over an `RCLike` field:

* `TauCeti.norm_two_inv_smul_add_le`: half the sum of two vectors of norm at most `B` has norm
  at most `B`, so the closed ball of radius `B` contains the midpoint of any two of its points;
* `TauCeti.norm_sum_smul_le_norm_sum_re_add_norm_sum_im`: splitting the scalar coefficients of a
  finite combination `∑ i ∈ s, a i • v i` into real and imaginary parts bounds its norm by the
  sum of the norms of the two combinations with real coefficients.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Half the sum of two vectors of norm at most `B` has norm at most `B`. -/
theorem norm_two_inv_smul_add_le {a b : E} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(2 : 𝕜)⁻¹ • (a + b)‖ ≤ B := by
  rw [norm_smul, norm_inv, RCLike.norm_two]
  linarith [norm_add_le a b]

end TauCeti
