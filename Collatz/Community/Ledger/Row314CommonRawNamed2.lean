import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53Whole22734
import Collatz.Community.Ledger.Row314Raw53Whole27299
import Collatz.Community.Ledger.Row314Raw53ShortProgressions

namespace CollatzConjecture.Row314CommonRawNamed2
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def licensed (v : Nat) : Prop :=
  v % 59049 = 26304 ∨
  v % 59049 = 38921 ∨
  v % 531441 = 339903 ∨
  v % 531441 = 84024 ∨
  v % 531441 = 333342 ∨
  v % 177147 = 164955 ∨
  v % 177147 = 64353 ∨
  v % 2187 = 1856 ∨
  v % 2187 = 398 ∨
  v % 6561 = 6473 ∨
  v % 19683 = 641

theorem at_raw (v : Nat) (hit : licensed v) : Paid (sourceIndex v) := by
  unfold licensed at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h
  · apply Row314CommonRawOriginal.transport v 26304 59049 22734 29194 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Whole22734.raw_original j inv prior
  · apply Row314CommonRawOriginal.transport v 38921 59049 27299 43197 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Whole27299.raw_original j inv prior
  · apply Row314CommonRawOriginal.transport v 339903 531441 42348 41916 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_42348 j inv prior
  · apply Row314CommonRawOriginal.transport v 84024 531441 376959 10361 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_376959 j inv prior
  · apply Row314CommonRawOriginal.transport v 333342 531441 527862 41106 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_527862 j inv prior
  · apply Row314CommonRawOriginal.transport v 164955 177147 135501 61025 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_135501 j inv prior
  · apply Row314CommonRawOriginal.transport v 64353 177147 139875 23807 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_139875 j inv prior
  · apply Row314CommonRawOriginal.transport v 1856 2187 1367 55635 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_1367 j inv prior
  · apply Row314CommonRawOriginal.transport v 398 2187 2096 11944 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_2096 j inv prior
  · apply Row314CommonRawOriginal.transport v 6473 6561 881 64663 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_881 j inv prior
  · apply Row314CommonRawOriginal.transport v 641 19683 5984 2136 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53ShortProgressions.original_5984 j inv prior

end CollatzConjecture.Row314CommonRawNamed2
#print axioms CollatzConjecture.Row314CommonRawNamed2.at_raw
