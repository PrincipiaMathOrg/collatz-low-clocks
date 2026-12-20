import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # A linear identity along shortcut orbits

`T = shortcutStep`, `x_i = T^i n`. One step reads `2 * T x = x + (x % 2) * (2 * x + 1)` for both
parities. Summing it over `i < k` telescopes:

* `sum_add_two_mul_iterate`: `∑ x_i + 2 * x_k = 2 * n + ∑ (x_i % 2) * (2 * x_i + 1)`;
* `sum_even_add`: with `E` the sum of the even `x_i`, `O` the sum of the odd `x_i` (`i < k`) and
  `e = shortcutOddCount k n`, `E + 2 * x_k = 2 * n + O + e`.

So the height of the orbit over its start is half the surplus `O + e - E`. On a cycle
(`sum_even_eq_of_cycle`) the even elements sum to the odd elements plus the number of odd
elements, `E = O + e`; and a start that reaches `1` after `k` steps has `E + 2 = 2 * n + O + e`
(`sum_even_of_reach_one`). -/

namespace CollatzConjecture.OrbitSumIdentity

open CollatzConjecture Finset

/-- One step, both parities at once. -/
theorem two_mul_step (x : ℕ) : 2 * shortcutStep x = x + x % 2 * (2 * x + 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have e := two_mul_shortcutStep_of_mod_two_eq_zero h
    rw [h]
    omega
  · have e := two_mul_shortcutStep_of_mod_two_eq_one h
    rw [h]
    omega

/-- The telescoped step identity. -/
theorem sum_add_two_mul_iterate (k n : ℕ) :
    ∑ i ∈ range k, shortcutStep^[i] n + 2 * shortcutStep^[k] n =
      2 * n + ∑ i ∈ range k, shortcutStep^[i] n % 2 * (2 * shortcutStep^[i] n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply' shortcutStep k n]
    have h := two_mul_step (shortcutStep^[k] n)
    omega

/-- The even elements against the odd elements of an orbit segment. -/
theorem sum_even_add (k n : ℕ) :
    ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 0 then shortcutStep^[i] n else 0) +
        2 * shortcutStep^[k] n =
      2 * n + ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 1 then shortcutStep^[i] n else 0) +
        shortcutOddCount k n := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply' shortcutStep k n,
      shortcutOddCount_succ_last k n]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] n) with h | h
    · have e := two_mul_shortcutStep_of_mod_two_eq_zero h
      have h1 : ¬shortcutStep^[k] n % 2 = 1 := by omega
      rw [if_pos h, if_neg h1]
      omega
    · have e := two_mul_shortcutStep_of_mod_two_eq_one h
      have h0 : ¬shortcutStep^[k] n % 2 = 0 := by omega
      rw [if_neg h0, if_pos h]
      omega

/-- The orbit never rises above its start by more than half of the odd sum plus the odd count. -/
theorem two_mul_iterate_le (k n : ℕ) :
    2 * shortcutStep^[k] n ≤
      2 * n + ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 1 then shortcutStep^[i] n else 0) +
        shortcutOddCount k n := by
  have h := sum_even_add k n
  omega

/-- On a cycle the even elements sum to the odd elements plus the number of odd elements. -/
theorem sum_even_eq_of_cycle {k n : ℕ} (h : shortcutStep^[k] n = n) :
    ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 0 then shortcutStep^[i] n else 0) =
      ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 1 then shortcutStep^[i] n else 0) +
        shortcutOddCount k n := by
  have e := sum_even_add k n
  rw [h] at e
  omega

/-- On a cycle the elements sum to twice the odd elements plus the number of odd elements. -/
theorem sum_eq_of_cycle {k n : ℕ} (h : shortcutStep^[k] n = n) :
    ∑ i ∈ range k, shortcutStep^[i] n =
      ∑ i ∈ range k, shortcutStep^[i] n % 2 * (2 * shortcutStep^[i] n + 1) := by
  have e := sum_add_two_mul_iterate k n
  rw [h] at e
  omega

/-- A start that reaches `1` after `k` steps. -/
theorem sum_even_of_reach_one {k n : ℕ} (h : shortcutStep^[k] n = 1) :
    ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 0 then shortcutStep^[i] n else 0) + 2 =
      2 * n + ∑ i ∈ range k, (if shortcutStep^[i] n % 2 = 1 then shortcutStep^[i] n else 0) +
        shortcutOddCount k n := by
  have e := sum_even_add k n
  rw [h] at e
  omega

end CollatzConjecture.OrbitSumIdentity
