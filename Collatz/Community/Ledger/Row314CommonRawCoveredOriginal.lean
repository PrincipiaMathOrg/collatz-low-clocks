import Collatz.Community.Ledger.Row314CommonRawNamed0
import Collatz.Community.Ledger.Row314CommonRawNamed1
import Collatz.Community.Ledger.Row314CommonRawNamed2
import Collatz.Community.Ledger.Row314CommonRawCarryBook00
import Collatz.Community.Ledger.Row314CommonRawCarryBook01
import Collatz.Community.Ledger.Row314CommonRawCarryBook02
import Collatz.Community.Ledger.Row314CommonRawCarryBook03
import Collatz.Community.Ledger.Row314CommonRawCarryBook04
import Collatz.Community.Ledger.Row314CommonRawCarryBook05
import Collatz.Community.Ledger.Row314CommonRawCarryBook06
import Collatz.Community.Ledger.Row314CommonRawCarryBook07
import Collatz.Community.Ledger.Row314CommonRawCarryBook08

namespace CollatzConjecture.Row314CommonRawCoveredOriginal
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def covered (v : Nat) : Prop :=
  Row314CommonRawNamed0.licensed v ∨
  Row314CommonRawNamed1.licensed v ∨
  Row314CommonRawNamed2.licensed v ∨
  Row314CommonRawCarryBook00.licensed v ∨
  Row314CommonRawCarryBook01.licensed v ∨
  Row314CommonRawCarryBook02.licensed v ∨
  Row314CommonRawCarryBook03.licensed v ∨
  Row314CommonRawCarryBook04.licensed v ∨
  Row314CommonRawCarryBook05.licensed v ∨
  Row314CommonRawCarryBook06.licensed v ∨
  Row314CommonRawCarryBook07.licensed v ∨
  Row314CommonRawCarryBook08.licensed v

theorem at_raw (v : Nat) (hit : covered v) : Paid (sourceIndex v) := by
  unfold covered at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Row314CommonRawNamed0.at_raw v h
  · exact Row314CommonRawNamed1.at_raw v h
  · exact Row314CommonRawNamed2.at_raw v h
  · exact Row314CommonRawCarryBook00.at_raw v h
  · exact Row314CommonRawCarryBook01.at_raw v h
  · exact Row314CommonRawCarryBook02.at_raw v h
  · exact Row314CommonRawCarryBook03.at_raw v h
  · exact Row314CommonRawCarryBook04.at_raw v h
  · exact Row314CommonRawCarryBook05.at_raw v h
  · exact Row314CommonRawCarryBook06.at_raw v h
  · exact Row314CommonRawCarryBook07.at_raw v h
  · exact Row314CommonRawCarryBook08.at_raw v h

theorem original (a : SignedRow) (ha : a ∈ rows) (k : Nat)
    (on : k % modulus = a.first → covered (a.offset + a.stride * (k / modulus)))
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) :=
  Row314CommonRawOriginal.original a ha k (fun h => at_raw _ (on h)) inv prior

end CollatzConjecture.Row314CommonRawCoveredOriginal
#print axioms CollatzConjecture.Row314CommonRawCoveredOriginal.at_raw
#print axioms CollatzConjecture.Row314CommonRawCoveredOriginal.original
