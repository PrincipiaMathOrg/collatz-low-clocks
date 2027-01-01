import Collatz.Community.Ledger.BOfFiveWords

/-!
# Six canonical words with `BOf = 1097684489`

Witness part `lean-1c5ac8e5a5f8` (note `n-1aa361485c`).
Existence only: minimality `f(6) = 1097684489` is exact-census
paper+finite and is NOT claimed here. Consumer: bridge item (e)
`m-f3191c395625` canonical-B multiplicity firsts, feeding the `e = 0`
join exclusion toward `noDivergentOrbit`. No Step/Q(B)/Gamma claim.
All values exact-verified in Python before submission.
-/

namespace CollatzConjecture.BOfSixWords

open CollatzConjecture.BAppendPrepend

/-- The six witness words, each strictly increasing with head `≥ 2`,
all have `BOf = 1097684489`. -/
theorem six_words_bof :
    BOf [2, 4, 5, 6, 7, 10, 14, 15, 17, 19, 20, 22, 23, 26, 27]
      = 1097684489 ∧
    BOf [2, 3, 6, 12, 14, 15, 17, 19, 20, 22, 23, 26, 27]
      = 1097684489 ∧
    BOf [2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 29]
      = 1097684489 ∧
    BOf [2, 5, 8, 9, 10, 11, 13, 16, 24, 27, 29] = 1097684489 ∧
    BOf [2, 3, 4, 7, 8, 18, 24, 27, 29] = 1097684489 ∧
    BOf [2, 4, 10, 18, 24, 27, 29] = 1097684489 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Each witness word is canonical: strictly increasing, head `≥ 2`. -/
theorem six_words_canonical :
    ([2, 4, 5, 6, 7, 10, 14, 15, 17, 19, 20, 22, 23, 26, 27] :
      List ℕ).Pairwise (· < ·) ∧
    ([2, 3, 6, 12, 14, 15, 17, 19, 20, 22, 23, 26, 27] :
      List ℕ).Pairwise (· < ·) ∧
    ([2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 29] :
      List ℕ).Pairwise (· < ·) ∧
    ([2, 5, 8, 9, 10, 11, 13, 16, 24, 27, 29] :
      List ℕ).Pairwise (· < ·) ∧
    ([2, 3, 4, 7, 8, 18, 24, 27, 29] : List ℕ).Pairwise (· < ·) ∧
    ([2, 4, 10, 18, 24, 27, 29] : List ℕ).Pairwise (· < ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The six witness words are pairwise distinct, so the value
`1097684489` has at least six canonical representatives. -/
theorem six_words_distinct :
    ([[2, 4, 5, 6, 7, 10, 14, 15, 17, 19, 20, 22, 23, 26, 27],
      [2, 3, 6, 12, 14, 15, 17, 19, 20, 22, 23, 26, 27],
      [2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 29],
      [2, 5, 8, 9, 10, 11, 13, 16, 24, 27, 29],
      [2, 3, 4, 7, 8, 18, 24, 27, 29],
      [2, 4, 10, 18, 24, 27, 29]] : List (List ℕ)).Nodup := by
  decide

end CollatzConjecture.BOfSixWords
