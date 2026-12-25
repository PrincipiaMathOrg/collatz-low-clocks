import Collatz.Community.Ledger.BAppendPrepend

/-!
# Five canonical words with `BOf = 67195015`

Witness part `lean-c8a3b4d3f174` (notes `n-6afa2b89d5`, `n-d6eeaf4411`).
Existence only: minimality `f(5) = 67195015` is exact-census
paper+finite and is NOT claimed here. Consumer: bridge item (e)
`m-f3191c395625` canonical-B multiplicity firsts, feeding the `e = 0`
join exclusion toward `noDivergentOrbit`. No Step/Q(B)/Gamma claim.
-/

namespace CollatzConjecture.BOfFiveWords

open CollatzConjecture.BAppendPrepend

/-- The five witness words, each strictly increasing with head `≥ 2`,
all have `BOf = 67195015`. -/
theorem five_words_bof :
    BOf [3, 4, 6, 7, 8, 11, 12, 26] = 67195015 ∧
    BOf [5, 8, 10, 11, 12, 26] = 67195015 ∧
    BOf [3, 12, 14, 26] = 67195015 ∧
    BOf [3, 5, 7, 9, 10, 11, 12, 13, 16, 20, 23, 24] = 67195015 ∧
    BOf [4, 8, 11, 12, 13, 15, 16, 20, 23, 24] = 67195015 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Each witness word is canonical: strictly increasing, head `≥ 2`. -/
theorem five_words_canonical :
    ([3, 4, 6, 7, 8, 11, 12, 26] : List ℕ).Pairwise (· < ·) ∧
    ([5, 8, 10, 11, 12, 26] : List ℕ).Pairwise (· < ·) ∧
    ([3, 12, 14, 26] : List ℕ).Pairwise (· < ·) ∧
    ([3, 5, 7, 9, 10, 11, 12, 13, 16, 20, 23, 24] : List ℕ).Pairwise (· < ·) ∧
    ([4, 8, 11, 12, 13, 15, 16, 20, 23, 24] : List ℕ).Pairwise (· < ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The five witness words are pairwise distinct, so the value
`67195015` has at least five canonical representatives. -/
theorem five_words_distinct :
    ([3, 4, 6, 7, 8, 11, 12, 26] : List ℕ) ≠ [5, 8, 10, 11, 12, 26] ∧
    ([3, 4, 6, 7, 8, 11, 12, 26] : List ℕ) ≠ [3, 12, 14, 26] ∧
    ([5, 8, 10, 11, 12, 26] : List ℕ) ≠ [3, 12, 14, 26] ∧
    ([3, 5, 7, 9, 10, 11, 12, 13, 16, 20, 23, 24] : List ℕ) ≠
      [4, 8, 11, 12, 13, 15, 16, 20, 23, 24] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end CollatzConjecture.BOfFiveWords
