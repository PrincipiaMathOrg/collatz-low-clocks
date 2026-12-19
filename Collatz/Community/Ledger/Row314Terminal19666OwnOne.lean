import Collatz.Community.Ledger.Row314OwnTwoLift

/-!
# `OwnOne` on the selected terminal line `y = 19666 + 1259712k`

Every `y = 19666 + 1259712k` has `y ≡ 82 (mod 576)`, and
`y ≡ 65170 (mod 147456)` exactly when `k ≡ 205 (mod 256)`. Hence
`Row314OwnTwoLift.OwnOne y ↔ k % 256 ≠ 205` (`ownOne_iff`): the line fails `OwnOne` on
the single class `k ≡ 205 (mod 256)` and nowhere else.

The terminal bound `parent ≤ 5y` and the automatic old-cost clauses of the source part are
not addressed here.
-/

namespace CollatzConjecture.Row314Terminal19666OwnOne

open Row314OwnTwoLift (OwnOne)

theorem mod576 (k : ℕ) : (19666 + 1259712 * k) % 576 = 82 := by omega

theorem bad_iff (k : ℕ) : (19666 + 1259712 * k) % 147456 = 65170 ↔ k % 256 = 205 := by omega

theorem ownOne_iff (k : ℕ) : OwnOne (19666 + 1259712 * k) ↔ k % 256 ≠ 205 := by
  unfold OwnOne
  simp only [ne_eq, bad_iff]
  exact ⟨fun h => h.2, fun h => ⟨mod576 k, h⟩⟩

end CollatzConjecture.Row314Terminal19666OwnOne
