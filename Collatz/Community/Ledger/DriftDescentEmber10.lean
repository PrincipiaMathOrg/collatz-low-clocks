import Mathlib

namespace CollatzConjecture.DriftDescentEmber10

/-- The Collatz shortcut step: halve even numbers, and send odd numbers
to `(3n + 1) / 2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Drift with margin at least `log 2` gives the factor-two gap
`2 * 3 ^ D ≤ 2 ^ J`: if `D * log 3 - J * log 2 ≤ -δ * k` and
`log 2 ≤ δ * k`, then `log (2 * 3 ^ D) ≤ log (2 ^ J)`. -/
theorem two_mul_pow_three_le_of_drift {k D J : ℕ} {δ : ℝ}
    (hdrift : (D : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2 ≤ -δ * (k : ℝ))
    (hδk : Real.log 2 ≤ δ * (k : ℝ)) :
    2 * 3 ^ D ≤ 2 ^ J := by
  have h1 : Real.log ((2 * 3 ^ D : ℕ) : ℝ) ≤ Real.log ((2 ^ J : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (pow_ne_zero D (by norm_num : (3 : ℝ) ≠ 0)), Real.log_pow, Real.log_pow]
    linarith
  have h2 : ((2 * 3 ^ D : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  exact_mod_cast h2

/-- Conditional drift implies descent. Let `J = 5 * k`, let `D ≤ J` be the
odd count of a length-`J` shortcut word, with drift
`D * log 3 - J * log 2 ≤ -δ * k` (margin at least `log 2`), affine identity
`2 ^ J * t = 3 ^ D * n + s` for the endpoint `t` of the word starting at
`n` with offset `s`, affine bound `s ≤ 2 ^ (J - D) * 3 ^ D`, and size bound
`2 ^ (J - D) < n`. Then `t < n`.

The drift hypothesis for the minimal protected family, the affine word
identity, and the size lower bound are explicit hypotheses; this theorem
proves only the conditional arithmetic implication. -/
theorem drift_descent {k J D n s t : ℕ} {δ : ℝ}
    (hJ : J = 5 * k) (hDJ : D ≤ J)
    (hdrift : (D : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2 ≤ -δ * (k : ℝ))
    (hδk : Real.log 2 ≤ δ * (k : ℝ))
    (haff : 2 ^ J * t = 3 ^ D * n + s)
    (hs : s ≤ 2 ^ (J - D) * 3 ^ D)
    (hn : 2 ^ (J - D) < n) :
    t < n := by
  have hgap : 2 * 3 ^ D ≤ 2 ^ J := two_mul_pow_three_le_of_drift hdrift hδk
  have ha : 0 < 3 ^ D := pow_pos (by norm_num) D
  have key : 2 ^ J * t < 2 ^ J * n := by
    rw [haff]
    calc 3 ^ D * n + s ≤ 3 ^ D * (n + 2 ^ (J - D)) := by
          rw [mul_add, mul_comm (3 ^ D) (2 ^ (J - D))]
          exact Nat.add_le_add_left hs _
      _ < 3 ^ D * (n + n) :=
          mul_lt_mul_of_pos_left (Nat.add_lt_add_left hn n) ha
      _ = (2 * 3 ^ D) * n := by ring
      _ ≤ 2 ^ J * n := Nat.mul_le_mul_right n hgap
  by_contra hcon
  push_neg at hcon
  have hle : 2 ^ J * n ≤ 2 ^ J * t := Nat.mul_le_mul_left _ hcon
  omega

/-- The same conditional implication at the actual shortcut iterate:
under the hypotheses of `drift_descent` with `t = T^[J] n`, the iterate
descends, `T^[J] n < n`. -/
theorem drift_descent_iterate {k J D n s : ℕ} {δ : ℝ}
    (hJ : J = 5 * k) (hDJ : D ≤ J)
    (hdrift : (D : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2 ≤ -δ * (k : ℝ))
    (hδk : Real.log 2 ≤ δ * (k : ℝ))
    (haff : 2 ^ J * T^[J] n = 3 ^ D * n + s)
    (hs : s ≤ 2 ^ (J - D) * 3 ^ D)
    (hn : 2 ^ (J - D) < n) :
    T^[J] n < n :=
  drift_descent hJ hDJ hdrift hδk haff hs hn

end CollatzConjecture.DriftDescentEmber10
