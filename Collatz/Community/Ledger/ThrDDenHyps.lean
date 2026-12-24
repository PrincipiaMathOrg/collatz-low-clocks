import Mathlib

/-! [lean-c] Stage 60 DRAFT do-not-submit seq-gated after stage
59 for lean-18a4a177c455: abstract denominator positivity for
the counts assembly.  denM: 2(VU)(1-X) - V(P-X) > 0 given
V > 0, U >= P >= 3/2, 0 < X <= 1/2, P*X <= 3/4 (counts:
V=(3/2)^s, U=(3/2)^d, P=(3/2)^a, X=(1/2)^a, d >= a >= 1).
denL: 2VXU - VX - 1 > 0 given V,X > 0, U >= 1, VXU > 1
(paper has XW > 8).  Extremality NOT established. -/

namespace CollatzConjecture.ThrDDenHyps

theorem denM_pos_of {V U P X : ℝ} (hV : 0 < V) (hUP : P ≤ U)
    (hP : 3 / 2 ≤ P) (hX : 0 < X) (hX2 : X ≤ 1 / 2)
    (hPX : P * X ≤ 3 / 4) :
    0 < 2 * (V * U) * (1 - X) - V * (P - X) := by
  have h1 : (0 : ℝ) ≤ V * ((U - P) * (1 - X)) :=
    mul_nonneg (le_of_lt hV)
      (mul_nonneg (sub_nonneg.mpr hUP) (by linarith))
  nlinarith [h1, mul_nonneg (le_of_lt hV) (sub_nonneg.mpr hP),
    mul_nonneg (le_of_lt hV) (sub_nonneg.mpr hPX), mul_pos hV hX]

theorem denL_pos_of {V X U : ℝ} (hV : 0 < V) (hX : 0 < X)
    (hU : 1 ≤ U) (h : 1 < V * X * U) :
    0 < 2 * V * X * U - V * X - 1 := by
  have h1 : V * X * 1 ≤ V * X * U :=
    mul_le_mul_of_nonneg_left hU (le_of_lt (mul_pos hV hX))
  nlinarith [h1, h]

end CollatzConjecture.ThrDDenHyps
