import Mathlib

/-! # What a cheap odd tower costs (n-b7b10cd6d8, observation 3)

If the tower start `Y = 2^N w' - 1` above a node `v` (`3^N w' = v + 1`) is paid at the
original price, `196609 Y < B`, then `196609 · 2^N (v+1) < 3^N (B + 196609)`: the tower length
must make `(3/2)^N` exceed `196609 (v+1) / (B + 196609)`. -/

namespace CollatzConjecture.GivenParentCheapness

/-- **The cheap tower inequality.** -/
theorem cheap_tower_needs (N w' v B : ℕ) (hw : 3 ^ N * w' = v + 1)
    (cheap : 196609 * (2 ^ N * w' - 1) < B) :
    196609 * 2 ^ N * (v + 1) < 3 ^ N * (B + 196609) := by
  have hw1 : 1 ≤ w' := by
    rcases Nat.eq_zero_or_pos w' with h | h
    · rw [h, mul_zero] at hw; omega
    · exact h
  have h2 : 1 ≤ 2 ^ N * w' := le_trans hw1 (Nat.le_mul_of_pos_left _ (by positivity))
  have c1 : 196609 * (2 ^ N * w') < B + 196609 := by omega
  have c2 := Nat.mul_lt_mul_of_pos_left c1 (show 0 < 3 ^ N by positivity)
  calc 196609 * 2 ^ N * (v + 1) = 3 ^ N * (196609 * (2 ^ N * w')) := by rw [← hw]; ring
    _ < 3 ^ N * (B + 196609) := c2

/-- **Contrapositive form.** If `3^N (B + 196609) ≤ 196609 · 2^N (v+1)`, no tower of length
exactly `N` above `v` is paid. -/
theorem no_cheap_tower (N w' v B : ℕ) (hw : 3 ^ N * w' = v + 1)
    (big : 3 ^ N * (B + 196609) ≤ 196609 * 2 ^ N * (v + 1)) :
    ¬ 196609 * (2 ^ N * w' - 1) < B := fun cheap =>
  absurd (cheap_tower_needs N w' v B hw cheap) (not_lt.mpr big)

end CollatzConjecture.GivenParentCheapness
