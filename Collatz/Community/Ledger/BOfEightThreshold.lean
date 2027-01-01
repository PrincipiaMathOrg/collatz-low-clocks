import Collatz.Community.Ledger.BOfSevenThreshold

/-!
# BOf eight threshold (PREP, do not submit until
BOfSevenThreshold lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Concrete instantiation at `q = 8`: the bounded-package maximum is
`M(8) = 3^8 - 2^9 = 6561 - 512 = 6049`. Exceeding `6049`, or reaching
`length + 1 > 8`, forces a channel `> 8`; no channel above `8` gives
`length < 8`, `length + 1 <= 8`, `BOf pos <= 6049`, `BOf pos < 6561`.
Abstract bounds only; `m(B_k) = 7` all-k NOT claimed (refuted
k=61,64), no Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfEightThreshold

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfThresholdPackage

/-- Either eight-threshold forces a channel exceeding `8`. -/
theorem exists_gt_eight_of_threshold_or (pos : List ℕ)
    (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x)
    (h : (6049 : ℤ) < BOf pos ∨ 8 < pos.length + 1) :
    ∃ x ∈ pos, 8 < x := by
  apply exists_gt_of_threshold_or pos 8 (by norm_num) hpair hge
  rcases h with hB | hlen
  · left
    norm_num at hB ⊢
    exact hB
  · exact Or.inr hlen

/-- No channel above `8` gives the concrete bounded package. -/
theorem bounded_eight_of_not_exists_gt (pos : List ℕ)
    (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hnot : ¬ ∃ x ∈ pos, 8 < x) :
    pos.length < 8 ∧ pos.length + 1 ≤ 8 ∧
      BOf pos ≤ (6049 : ℤ) ∧ BOf pos < (6561 : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    bounded_of_not_exists_gt pos 8 (by norm_num) hpair hge hnot
  refine ⟨h1, h2, ?_, ?_⟩ <;> norm_num at h3 h4 ⊢ <;> assumption

end CollatzConjecture.BOfEightThreshold
