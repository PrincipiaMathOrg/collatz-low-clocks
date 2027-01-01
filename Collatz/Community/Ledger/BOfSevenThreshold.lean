import Collatz.Community.Ledger.BOfThresholdMonotone

/-!
# BOf seven threshold (PREP, do not submit until
BOfThresholdMonotone lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Concrete instantiation at `q = 7`: the bounded-package maximum is
`M(7) = 3^7 - 2^8 = 2187 - 256 = 1931`. Exceeding `1931`, or reaching
`length + 1 > 7`, forces a channel `> 7`; no channel above `7` gives
`length < 7`, `length + 1 <= 7`, `BOf pos <= 1931`, `BOf pos < 2187`.
Abstract bounds only; `m(B_k) = 7` all-k NOT claimed (refuted
k=61,64), no Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfSevenThreshold

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfThresholdPackage

/-- Either seven-threshold forces a channel exceeding `7`. -/
theorem exists_gt_seven_of_threshold_or (pos : List ℕ)
    (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x)
    (h : (1931 : ℤ) < BOf pos ∨ 7 < pos.length + 1) :
    ∃ x ∈ pos, 7 < x := by
  apply exists_gt_of_threshold_or pos 7 (by norm_num) hpair hge
  rcases h with hB | hlen
  · left
    norm_num at hB ⊢
    exact hB
  · exact Or.inr hlen

/-- No channel above `7` gives the concrete bounded package. -/
theorem bounded_seven_of_not_exists_gt (pos : List ℕ)
    (hpair : pos.Pairwise (· < ·))
    (hge : ∀ x ∈ pos, 2 ≤ x) (hnot : ¬ ∃ x ∈ pos, 7 < x) :
    pos.length < 7 ∧ pos.length + 1 ≤ 7 ∧
      BOf pos ≤ (1931 : ℤ) ∧ BOf pos < (2187 : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    bounded_of_not_exists_gt pos 7 (by norm_num) hpair hge hnot
  refine ⟨h1, h2, ?_, ?_⟩ <;> norm_num at h3 h4 ⊢ <;> assumption

end CollatzConjecture.BOfSevenThreshold
