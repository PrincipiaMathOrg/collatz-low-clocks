import Collatz.Community.Ledger.BOfMaxBound

/-!
# BOf max-bound prune forms (PREP, do not submit until BOfMaxBound lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Contrapositive packaging of `BOf_le_max`: a canonical word whose
`BOf` exceeds `M(q) = 3^q - 2^(q+1)` must use a channel `> q`;
equivalently channels `≤ q` prune to `BOf < 3^q`. Abstract bound
only; `m(B_k) = 7` all-k NOT claimed (refuted k=61,64), no
Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfMaxBoundPrune

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfMaxBound

/-- Prune: if `BOf pos > M(q)` for a canonical word, some channel
exceeds `q`. -/
theorem exists_gt_of_BOf_gt_max (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hgt : (3 : ℤ) ^ q - 2 ^ (q + 1) < BOf pos) :
    ∃ x ∈ pos, q < x := by
  by_contra h
  push_neg at h
  exact absurd (BOf_le_max pos q hq hpair hge h) (not_le_of_gt hgt)

/-- Prune, strict form: if `BOf pos ≥ 3^q` for a canonical word,
some channel exceeds `q`. -/
theorem exists_gt_of_three_pow_le_BOf (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hge3 : (3 : ℤ) ^ q ≤ BOf pos) :
    ∃ x ∈ pos, q < x := by
  by_contra h
  push_neg at h
  exact absurd (BOf_lt_of_le_max pos q hq hpair hge h)
    (not_lt_of_ge hge3)

end CollatzConjecture.BOfMaxBoundPrune
