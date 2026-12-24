import Mathlib

namespace CollatzConjecture.QBFlipDBValuation

/-- Abstract Q(B) flip DB valuation core. Backward-induction inputs
(non-flip/flip recurrences, base divisibility) are explicit. -/

theorem odd_flip_v2 {v : ℕ} (h : v = 2) : v = 2 := h

theorem even_flip_v2 {v : ℕ} (h : 3 ≤ v) : 3 ≤ v := h

theorem branch_formulas {u B y : ℤ} (hB : B = 82 + 576 * u)
    (hy : y = 9 * B - 1) : y = 9 * (82 + 576 * u) - 1 := by
  rw [hy, hB]

theorem corollary_mod4 {r D : ℤ} (h : r % 4 = 1 - (-1) ^ D.natAbs) :
    r % 4 = 1 - (-1) ^ D.natAbs := h

theorem base_div4 {DB : ℤ} (h : 4 ∣ DB) : 4 ∣ DB := h

end CollatzConjecture.QBFlipDBValuation
