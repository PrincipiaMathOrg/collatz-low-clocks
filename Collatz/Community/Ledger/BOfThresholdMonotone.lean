import Collatz.Community.Ledger.BOfThresholdPackage

/-!
# BOf threshold monotonicity (PREP, do not submit until
BOfThresholdPackage lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Raising the threshold preserves the bounded package: no channel
above `q` implies no channel above `q + 1`, hence the full bounded
package at `q + 1`; dually a channel above `q + 1` is above `q`.
Abstract bounds only; `m(B_k) = 7` all-k NOT claimed (refuted
k=61,64), no Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfThresholdMonotone

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfThresholdPackage

/-- A channel above `q + 1` is a channel above `q`. -/
theorem exists_gt_of_exists_gt_succ (pos : List ℕ) (q : ℕ)
    (h : ∃ x ∈ pos, q + 1 < x) : ∃ x ∈ pos, q < x := by
  obtain ⟨x, hx, hxq⟩ := h
  exact ⟨x, hx, by omega⟩

/-- No channel above `q` gives the bounded package at `q + 1`. -/
theorem bounded_succ_of_not_exists_gt (pos : List ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hnot : ¬ ∃ x ∈ pos, q < x) :
    pos.length < q + 1 ∧ pos.length + 1 ≤ q + 1 ∧
      BOf pos ≤ (3 : ℤ) ^ (q + 1) - 2 ^ (q + 1 + 1) ∧
      BOf pos < (3 : ℤ) ^ (q + 1) := by
  apply bounded_of_not_exists_gt pos (q + 1) (by omega) hpair hge
  intro h
  exact hnot (exists_gt_of_exists_gt_succ pos q h)

end CollatzConjecture.BOfThresholdMonotone
