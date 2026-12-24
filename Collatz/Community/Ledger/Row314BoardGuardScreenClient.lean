import Collatz.Community.Ledger.Row314BoardGuardScreen

namespace CollatzConjecture.Row314BoardGuardScreenClient

open Row314BoardGuardScreen (MayOwe)
open Row314BoardOriginalRemaining (Required)

/-- The first buyer in this progression is 65170 at u = 113. All of its
lifts fail the second congruence in the original OwnOne guard. -/
theorem buyer65170_lifts (j : ℕ) : ¬MayOwe (113 + 256*j) := by
  intro hit
  have guard := hit.1.2
  change (82 + 288*(2*(113 + 256*j))) % 147456 ≠ 65170 at guard
  omega

theorem buyer65170_required (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) : Required P (113 + 256*j) :=
  Row314BoardGuardScreen.outside inv (buyer65170_lifts j)

end CollatzConjecture.Row314BoardGuardScreenClient
