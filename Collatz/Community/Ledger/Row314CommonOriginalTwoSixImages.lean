import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53TwoSixImages

namespace CollatzConjecture.Row314CommonOriginalTwoSixImages
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
open Row314CommonRawOriginal (Paid)

theorem paid2652 (x : Nat) (cell : x % 19683 = 2652) : Paid (sourceIndex x) := by
  apply Row314CommonRawOriginal.transport x 2652 19683 1512 8832 (by decide +kernel) cell
  intro j P inv prior
  exact Row314Raw53TwoSixImages.raw1512 j inv prior

theorem paid13385 (x : Nat) (cell : x % 19683 = 13385) : Paid (sourceIndex x) := by
  apply Row314CommonRawOriginal.transport x 13385 19683 7712 44568 (by decide +kernel) cell
  intro j P inv prior
  exact Row314Raw53TwoSixImages.raw7712 j inv prior

theorem original (row : SignedRow) (member : row ∈ rows) (k : Nat)
    (hit : k % modulus = row.first → (row.offset + row.stride * (k / modulus)) % 19683 = 2652 ∨
       (row.offset + row.stride * (k / modulus)) % 19683 = 13385)
    {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314CommonRawOriginal.original row member k _ inv below
  intro h
  rcases hit h with a | b
  · exact paid2652 _ a
  · exact paid13385 _ b

#print axioms original
end CollatzConjecture.Row314CommonOriginalTwoSixImages
