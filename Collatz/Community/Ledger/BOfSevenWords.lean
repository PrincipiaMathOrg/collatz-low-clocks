import Collatz.Community.Ledger.BAppendPrepend

/-!
Seven canonical words with `BOf = 17230313971` (f(7) witness, n-363ef2d76c).

Consumer: clock-to-Step bridge item (e) `m-f3191c395625`, multiplicity
firsts feeding the e = 0 join exclusion toward `noDivergentOrbit`.
Existence/witness only: minimality of f(7) is NOT claimed here
(f(7) ∈ (4324113799, 17230313971], minimality open).
No Step/Q(B)/Gamma claim.
-/

namespace BOfSevenWords

open CollatzConjecture.BAppendPrepend

/-- The seven witness words. -/
def sevenWords : List (List ℕ) :=
  [[2, 3, 6, 8, 9, 12, 15, 17, 19, 20, 22, 23, 24, 25, 31, 32],
   [2, 5, 11, 12, 15, 17, 19, 20, 22, 23, 24, 25, 31, 32],
   [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 21, 24, 25, 27, 31, 32],
   [2, 4, 8, 11, 15, 16, 17, 21, 22, 34],
   [2, 3, 4, 7, 9, 10, 11, 13, 19, 21, 22, 34],
   [2, 3, 5, 6, 11, 12, 24, 34],
   [2, 8, 11, 12, 24, 34]]

theorem sevenWords_length : sevenWords.length = 7 := by decide

theorem sevenWords_nodup : sevenWords.Nodup := by decide

/-- Each witness word is canonical: strictly increasing with head ≥ 2. -/
theorem sevenWords_canonical :
    ∀ w ∈ sevenWords, List.Pairwise (· < ·) w ∧ 2 ≤ w.head! := by
  decide

/-- All seven witness words have `BOf = 17230313971`. -/
theorem sevenWords_BOf :
    ∀ w ∈ sevenWords, BOf w = 17230313971 := by
  intro w hw
  fin_cases hw <;>
    · show (cOf _ : ℤ) - 3 ^ (List.length _) = 17230313971
      norm_num [cOf]

end BOfSevenWords
