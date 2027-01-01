import Mathlib

/- Anchor family cover unmarked owner complement: budget slice.
Third staged slice of lean-5c6af686802e, deepening AnchorCoverCore
and AnchorDescentCore. Concrete signed centres, remaining z masks,
exact clocks/stock and literal marked price are NOT established
here. This file proves: strict descent reaches 0 in at most x steps
and every positive iterate is strictly below the start; two-contact
clock/stock budgets; signed-centre interval width; half-discounted
marked price bound. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.AnchorBudgetCore

/-- Sharp descent bound: after n strict-descent steps the value is at
most x - n (truncated), so descent cannot stall above zero. -/
theorem descent_sub_le {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) (h0 : f 0 = 0) (x n : ℕ) :
    f^[n] x ≤ x - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hy : 0 < f^[n] x
    · have hlt := h _ hy
      omega
    · simp only [not_lt, Nat.le_zero] at hy
      rw [hy, h0]
      exact Nat.zero_le _

/-- Strict descent reaches 0 within x steps. -/
theorem descent_reaches_zero {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) (h0 : f 0 = 0) (x : ℕ) :
    f^[x] x = 0 := by
  have := descent_sub_le h h0 x x
  omega

/-- Every positive iterate of a strict descent from a positive start
is strictly below the start, so no iterate returns to the start. -/
theorem descent_iterate_lt {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) (h0 : f 0 = 0)
    {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    f^[n] x < x := by
  have h1 : f^[n] x ≤ x - n := descent_sub_le h h0 x n
  omega

/-- Two-contact budget: two clock/stock products each at most 2^130
sum to at most 2^131. -/
theorem two_contact_budget {c1 s1 c2 s2 : ℕ}
    (h1 : c1 ≤ 2 ^ 65) (h2 : s1 ≤ 2 ^ 65)
    (h3 : c2 ≤ 2 ^ 65) (h4 : s2 ≤ 2 ^ 65) :
    c1 * s1 + c2 * s2 ≤ 2 ^ 131 := by
  have e1 : c1 * s1 ≤ 2 ^ 65 * 2 ^ 65 := Nat.mul_le_mul h1 h2
  have e2 : c2 * s2 ≤ 2 ^ 65 * 2 ^ 65 := Nat.mul_le_mul h3 h4
  have e3 : (2 : ℕ) ^ 131 = 2 * (2 ^ 65 * 2 ^ 65) := by ring
  omega

/-- The stock bound 2^65 is even, so any clock times the full stock
bound is even. -/
theorem clock_mul_stock_even (clock : ℕ) :
    (clock * 2 ^ 65) % 2 = 0 := by
  have h : clock * 2 ^ 65 = 2 * (clock * 2 ^ 64) := by ring
  omega

/-- Signed centres in [-B, B] differ by at most the interval width
2 * B. -/
theorem signed_centre_diff_le {a b B : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) : a - b ≤ 2 * B := by
  have h1 : a ≤ B := (abs_le.mp ha).2
  have h2 : -B ≤ b := (abs_le.mp hb).1
  linarith

/-- Half-discounted marked price: a discount factor at most 1/2
gives price at most half the marked bound. -/
theorem marked_price_half_le {price marked factor : ℚ}
    (h : price ≤ marked * factor) (hf : factor ≤ 1 / 2)
    (hm : 0 ≤ marked) : price ≤ marked / 2 := by
  have hle : marked * factor ≤ marked * (1 / 2) :=
    mul_le_mul_of_nonneg_left hf hm
  linarith

/-- Covered masks plus discounted masks: if discounted is zero then
covered is the total (hypothesis form). -/
theorem covered_eq_total_of_discounted_zero
    {covered discounted total : ℕ}
    (h : covered + discounted = total) (hd : discounted = 0) :
    covered = total := by omega

end CollatzConjecture.AnchorBudgetCore
