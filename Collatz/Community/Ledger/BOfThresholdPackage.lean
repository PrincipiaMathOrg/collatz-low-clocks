import Collatz.Community.Ledger.BOfStrictThreshold

/-!
# BOf threshold package (PREP, do not submit until
BOfStrictThreshold lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Combined threshold form: exceeding the bounded-package maximum
`M(q) = 3^q - 2^(q+1)` or reaching `length + 1 > q` forces a
channel `> q`; and if no channel exceeds `q` the full bounded
package holds. Abstract bounds only; `m(B_k) = 7` all-k NOT
claimed (refuted k=61,64), no Step/Q(B)/Gamma/identification
claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfThresholdPackage

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfDichotomy
open CollatzConjecture.BOfStrictThreshold

/-- Either sharp threshold forces a channel exceeding `q`. -/
theorem exists_gt_of_threshold_or (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x)
    (h : (3 : ℤ) ^ q - 2 ^ (q + 1) < BOf pos ∨ q < pos.length + 1) :
    ∃ x ∈ pos, q < x := by
  rcases h with hB | hlen
  · exact exists_gt_of_M_lt_BOf pos q hq hpair hge hB
  · exact exists_gt_of_length_add_one_gt pos q hq hpair hge hlen

/-- No channel above `q` gives the full bounded package. -/
theorem bounded_of_not_exists_gt (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hnot : ¬ ∃ x ∈ pos, q < x) :
    pos.length < q ∧ pos.length + 1 ≤ q ∧
      BOf pos ≤ (3 : ℤ) ^ q - 2 ^ (q + 1) ∧ BOf pos < (3 : ℤ) ^ q := by
  rcases exists_gt_or_bounded pos q hq hpair hge with h | hbound
  · exact absurd h hnot
  · exact hbound

end CollatzConjecture.BOfThresholdPackage
