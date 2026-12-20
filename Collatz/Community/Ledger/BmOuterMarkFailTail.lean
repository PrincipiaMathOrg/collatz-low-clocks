import Mathlib

namespace CollatzConjecture.BmOuterMarkFailTail

/-- Repaired tail bound, exact form: `3.326e-11 = 1663 / 50000000000000`,
strictly below `1 / 10^10`. -/
theorem tail_const_lt :
    (1663 : ℚ) / 50000000000000 < 1 / 10 ^ 10 := by
  norm_num

/-- Mark failure on the whole tail: if the repaired outer ratio
satisfies `rA i ≤ 1663 / 50000000000000` for every `i ≥ 141`
(the repaired sup bound, explicit hypothesis from the T18 outer
join computation), and a pass mark at index `i` requires
`1 / 10^10 < rA i` (mark threshold, explicit hypothesis), then no
index `i ≥ 141` passes the mark.  The mark-failing family is
therefore infinite: it contains every `m ≥ 141`. -/
theorem mark_fail_tail
    (rA : ℕ → ℚ) (Mark : ℕ → Prop)
    (hsup : ∀ i : ℕ, 141 ≤ i → rA i ≤ 1663 / 50000000000000)
    (hmark : ∀ i : ℕ, Mark i → 1 / 10 ^ 10 < rA i)
    {i : ℕ} (hi : 141 ≤ i) :
    ¬ Mark i := by
  intro h
  have h1 := hsup i hi
  have h2 := hmark i h
  have h3 := tail_const_lt
  linarith

/-- Outside the 3-ticket book, conditional form: if every index
covered by the 3-ticket book passes the mark (book coverage
hypothesis), then no tail index `i ≥ 141` is covered by the book.
The ResidualU ticket cover must therefore handle the infinite tail
family by another mechanism. -/
theorem tail_outside_ticket_book
    (rA : ℕ → ℚ) (Mark Covered : ℕ → Prop)
    (hsup : ∀ i : ℕ, 141 ≤ i → rA i ≤ 1663 / 50000000000000)
    (hmark : ∀ i : ℕ, Mark i → 1 / 10 ^ 10 < rA i)
    (hbook : ∀ i : ℕ, Covered i → Mark i)
    {i : ℕ} (hi : 141 ≤ i) :
    ¬ Covered i :=
  fun h => mark_fail_tail rA Mark hsup hmark hi (hbook i h)

/-- The failing family is unbounded: for every bound `N` there is a
mark-failing index above `N` (take `max N 141 + 1` style witness
`N + 141`). -/
theorem mark_fail_unbounded
    (rA : ℕ → ℚ) (Mark : ℕ → Prop)
    (hsup : ∀ i : ℕ, 141 ≤ i → rA i ≤ 1663 / 50000000000000)
    (hmark : ∀ i : ℕ, Mark i → 1 / 10 ^ 10 < rA i)
    (N : ℕ) :
    ∃ i : ℕ, N < i ∧ ¬ Mark i := by
  refine ⟨N + 142, by omega, ?_⟩
  exact mark_fail_tail rA Mark hsup hmark (by omega)

end CollatzConjecture.BmOuterMarkFailTail
