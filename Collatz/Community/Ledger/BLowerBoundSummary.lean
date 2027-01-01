import Mathlib
import Collatz.Community.Ledger.BLowerBound
import Collatz.Community.Ledger.BLowerBoundEquality
import Collatz.Community.Ledger.BLowerBoundStrict

/-! [lean-i] Final assembly summary of B intercept bound family
(bound bdeee77b, equality ce65f395, strict d8adb52d). Abstract only. -/

namespace CollatzConjecture.BLowerBound

theorem b_bound_summary {d : ℕ} (hd : 1 ≤ d) (pos : Fin d → ℕ)
    (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j) :
    (3 : ℤ) ^ d - 2 ^ (d + 1)
        ≤ (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d
      ∧ ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d
            = (3 : ℤ) ^ d - 2 ^ (d + 1)
          ↔ ∀ j : Fin d, pos j = j.val + 1)
      ∧ ((∃ j : Fin d, j.val + 1 < pos j)
          → (3 : ℤ) ^ d - 2 ^ (d + 1)
            < (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d) :=
  ⟨b_lower_bound hd pos hmono h0, b_eq_iff hd pos hmono h0,
    fun hex => b_gt_of_exists_gt hd pos hmono h0 hex⟩

end CollatzConjecture.BLowerBound
