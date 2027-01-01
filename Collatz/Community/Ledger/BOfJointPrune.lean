import Collatz.Community.Ledger.BOfBoundedPackage

/-!
# BOf joint length/value prune (PREP, do not submit until BOfBoundedPackage lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Joint contrapositive: a canonical word (strictly increasing channels,
every entry `≥ 2`) that either has at least `q ≥ 2` channels or has
`BOf` exceeding `M(q) = 3^q - 2^(q+1)` must use a channel `> q`.
Strict bounded form: entries in `[2, q]` give `length < q` and
`BOf pos < 3^q`. Abstract bounds only; `m(B_k) = 7` all-k NOT claimed
(refuted k=61,64), no Step/Q(B)/Gamma/identification claim,
Collatz not proved.
-/

namespace CollatzConjecture.BOfJointPrune

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfMaxBound
open CollatzConjecture.BOfMaxBoundPrune
open CollatzConjecture.BOfChannelCount
open CollatzConjecture.BOfBoundedPackage

/-- Joint prune: length at least `q`, or `BOf` above `M(q)`, forces
a channel exceeding `q`. -/
theorem exists_gt_of_length_or_BOf_gt (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x)
    (h : q ≤ pos.length ∨ (3 : ℤ) ^ q - 2 ^ (q + 1) < BOf pos) :
    ∃ x ∈ pos, q < x := by
  rcases h with hlen | hgt
  · exact exists_gt_of_length_le pos q hq hpair hge hlen
  · exact exists_gt_of_BOf_gt_max pos q hq hpair hge hgt

/-- Strict bounded package: entries in `[2, q]` give
`length < q` and `BOf pos < 3^q`. -/
theorem bounded_strict_package (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hle : ∀ x ∈ pos, x ≤ q) :
    pos.length < q ∧ BOf pos < (3 : ℤ) ^ q := by
  obtain ⟨hlen, _hB⟩ := bounded_package pos q hq hpair hge hle
  exact ⟨by omega, BOf_lt_of_le_max pos q hq hpair hge hle⟩

end CollatzConjecture.BOfJointPrune
