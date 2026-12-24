import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53Whole1767

namespace CollatzConjecture.Row314CommonSource1767
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
open Row314CommonRawOriginal (Paid)

theorem paid432 (x : Nat) (cell : x % 6561 = 432) : Paid (sourceIndex x) := by
  apply Row314CommonRawOriginal.transport x 432 6561 1767 4321 (by decide +kernel) cell
  intro j P inv prior
  exact Row314Raw53Whole1767.joined j inv prior

theorem original (row : SignedRow) (member : row ∈ rows) (k : Nat)
    (hit : k % modulus = row.first → (row.offset + row.stride * (k / modulus)) % 6561 = 432)
    {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314CommonRawOriginal.original row member k _ inv below
  intro h
  exact paid432 _ (hit h)

#print axioms paid432
#print axioms original
end CollatzConjecture.Row314CommonSource1767
