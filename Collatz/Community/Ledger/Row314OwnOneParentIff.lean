import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.Row314OwnOneParentIff

open Row314OwnTwoLift (OwnOne)
open Row314CommonRank (parent)

/-- OwnOne at a row-314 parent, in terms of the parent index `h`:
`OwnOne (82 + 288*h)` holds exactly when `h` is even and
`h % 512 ≠ 226`. The excluded class is the `u = 113 mod 256`
class for `h = 2*u` (buyer `82 + 576*u`). -/
theorem ownOne_parent_iff (h : ℕ) :
    OwnOne (parent h) ↔ h % 2 = 0 ∧ h % 512 ≠ 226 := by
  unfold OwnOne parent
  omega

/-- The same characterization with the buyer written out. -/
theorem ownOne_buyer_iff (h : ℕ) :
    OwnOne (82 + 288 * h) ↔ h % 2 = 0 ∧ h % 512 ≠ 226 := by
  unfold OwnOne
  omega

end CollatzConjecture.Row314OwnOneParentIff
