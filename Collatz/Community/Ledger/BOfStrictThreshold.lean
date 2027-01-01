import Collatz.Community.Ledger.BOfContrapositive

/-!
# BOf strict threshold forms (PREP, do not submit until
BOfContrapositive lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Sharp forms: exceeding the bounded-package maximum
`M(q) = 3^q - 2^(q+1)`, or reaching `length + 1 > q`, forces a
channel `> q` for a canonical word at `q ≥ 2`. Abstract bounds only;
`m(B_k) = 7` all-k NOT claimed (refuted k=61,64), no
Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfStrictThreshold

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfDichotomy
open CollatzConjecture.BOfContrapositive

/-- Sharp value threshold: `M(q) < BOf pos` forces a channel `> q`. -/
theorem exists_gt_of_M_lt_BOf (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x)
    (hB : (3 : ℤ) ^ q - 2 ^ (q + 1) < BOf pos) :
    ∃ x ∈ pos, q < x := by
  rcases exists_gt_or_bounded pos q hq hpair hge with h | ⟨-, -, hle, -⟩
  · exact h
  · linarith

/-- Sharp length threshold: `q < length + 1` forces a channel `> q`. -/
theorem exists_gt_of_length_add_one_gt (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hlen : q < pos.length + 1) :
    ∃ x ∈ pos, q < x :=
  exists_gt_of_length_ge pos q hq hpair hge (by omega)

end CollatzConjecture.BOfStrictThreshold
