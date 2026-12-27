import Collatz.Community.Ledger.TriplingThirtyFiveProfiles
import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.TriplingThirteenCoreMinusOne

open TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open TriplingThirtyFiveProfiles (core)

/-- All ternary cofactors use the same two purchases on this dyadic class. -/
def cover : NCover := .word [2,2,0,0,0,4,2,2,2,1,1,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3,3]

theorem certificate : gSafe core 38 38 cover 65535 65536 = true := by decide +kernel

/-- Descent at the comparison's original parent, for the entire class n = -1 mod 65536. -/
theorem descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith (rank core) P B) (k : ℕ)
    (budget : 38 * (65535 + 65536*k) ≤ rank core B) :
    ∃ y, 0 < y ∧ y < 65535 + 65536*k ∧ (P (65535 + 65536*k) ↔ P y) := by
  obtain ⟨y, pos, small, label⟩ := gSafe_sound hp (prices core) below cover 65535 65536 k certificate budget
  exact ⟨y, pos, by omega, label⟩

#print axioms certificate
#print axioms descent
end CollatzConjecture.TriplingThirteenCoreMinusOne
