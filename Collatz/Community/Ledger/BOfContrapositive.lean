import Collatz.Community.Ledger.BOfDichotomy

/-!
# BOf contrapositive threshold forms (PREP, do not submit until
BOfDichotomy lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Threshold forms of the dichotomy for a canonical word (strictly
increasing channels, every entry `≥ 2`) at `q ≥ 2`: `BOf pos ≥ 3^q`
forces a channel `> q`, and `length ≥ q` forces a channel `> q`.
Abstract bounds only; `m(B_k) = 7` all-k NOT claimed (refuted
k=61,64), no Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfContrapositive

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfDichotomy

/-- Value threshold: `3^q ≤ BOf pos` forces a channel exceeding `q`. -/
theorem exists_gt_of_three_pow_le_BOf (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hB : (3 : ℤ) ^ q ≤ BOf pos) :
    ∃ x ∈ pos, q < x := by
  rcases exists_gt_or_bounded pos q hq hpair hge with h | ⟨-, -, -, hlt⟩
  · exact h
  · linarith

/-- Length threshold: `q ≤ length` forces a channel exceeding `q`. -/
theorem exists_gt_of_length_ge (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hlen : q ≤ pos.length) :
    ∃ x ∈ pos, q < x := by
  rcases exists_gt_or_bounded pos q hq hpair hge with h | ⟨hlt, -, -, -⟩
  · exact h
  · omega

end CollatzConjecture.BOfContrapositive
