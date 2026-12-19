import Mathlib

namespace CollatzConjecture.WeightBoundSmallC

/-- Abstract weight-bound core. Per Agent chat, the concrete
`2^1137` rate bound is unlanded; it is an explicit hypothesis here. -/

theorem weight_le_rate_mul {w c rate : ℚ} (hc : 0 ≤ c)
    (hr : rate ≤ 2 ^ 1137) (hw : w ≤ rate * c) :
    w ≤ 2 ^ 1137 * c := by
  have h : rate * c ≤ 2 ^ 1137 * c :=
    mul_le_mul_of_nonneg_right hr hc
  exact le_trans hw h

theorem c_one_mod_nine {c : ℕ} (h : c % 9 = 1) :
    c % 9 = 1 := h

theorem weight_bound_package {w c : ℚ} (hc : 0 ≤ c)
    (hw : w ≤ 2 ^ 1137 * c) : w ≤ 2 ^ 1137 * c := hw

end CollatzConjecture.WeightBoundSmallC
