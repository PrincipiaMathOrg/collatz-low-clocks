import Mathlib

namespace CollatzConjecture.MersenneUnfundedTariff

/-- Translate the surviving signed transfer to the physical family helper. -/
theorem physical_equation {X ell : ℕ}
    (h : 3^12 * ell + 587093 = 2^19 * X) :
    59049 * (10+144*ell) + 8802998 = 8388608 * X := by
  norm_num at h ⊢
  omega

/-- The original off-support price is too large on the physical Mersenne ray. -/
theorem outside_price_fails {X B c : ℕ} (hX : 128 ≤ X)
    (hB : B + 134 = 144*X)
    (hc : 59049*c + 8802998 = 8388608*X) :
    B < 9*196609*c := by
  omega

end CollatzConjecture.MersenneUnfundedTariff
