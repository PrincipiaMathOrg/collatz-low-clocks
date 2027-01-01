import Mathlib
import Collatz.Community.Ledger.CycleLevelSandwich

/-!
# The exact product formula along a shortcut orbit, and `Λ ≤ ∑ 1/(3x)` on a cycle

Step 1 of removing the hypothesis `hlam` (`2^S < 2·3^K`) from the all-`K` corollary
`CycleComplexityRhin.blockComplexity_gt_of_rhin` (paper source n-d0ae4bd635, Corollary 3). The
repair of the `λ` bound is Dingus176's (an auditor for @mali; `work/d176-audit/AUDIT.md`): the odd
terms of a cycle are distinct odd integers `≥ m`, so `Λ = ∑ log(1 + 1/(3x_i))` is small. This file
gives the exact identity behind `Λ = ∑ log(1 + 1/(3x_i))`.

* `prod_formula`: for every `n, j`, with `x_i = T^i n` (`T = shortcutStep`),
  `2^j · ∏_{i<j, x_i odd} x_i · T^j n = ∏_{i<j, x_i odd} (3 x_i + 1) · n`.
* `lam_le_sum`: on a cycle `T^S m = m`, `0 < m`, with `K = oddBefore m S`,
  `S log 2 - K log 3 ≤ ∑_{i<S, x_i odd} 1/(3 x_i)`.

Collatz is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.CycleOddProduct

open Finset CycleLevelSandwich

/-- `x` if `x` is odd, else `1`. -/
def oddOr1 (x : ℕ) : ℕ := if x % 2 = 1 then x else 1

/-- `3x + 1` if `x` is odd, else `1`. -/
def upOr1 (x : ℕ) : ℕ := if x % 2 = 1 then 3 * x + 1 else 1

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr h))]

/-- One step: `2 · oddOr1 y · T y = upOr1 y · y`. -/
theorem one_step (y : ℕ) : 2 * oddOr1 y * shortcutStep y = upOr1 y * y := by
  unfold oddOr1 upOr1
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have h1 : ¬ (y % 2 = 1) := by omega
    rw [if_neg h1, if_neg h1, step_even h]
    omega
  · rw [if_pos h, if_pos h, step_odd h]
    have : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
    calc 2 * y * ((3 * y + 1) / 2) = y * (2 * ((3 * y + 1) / 2)) := by ring
      _ = y * (3 * y + 1) := by rw [this]
      _ = (3 * y + 1) * y := by ring

/-- **Exact product formula** along any shortcut orbit. -/
theorem prod_formula (n : ℕ) : ∀ j : ℕ,
    2 ^ j * (∏ i ∈ range j, oddOr1 (shortcutStep^[i] n)) * shortcutStep^[j] n =
      (∏ i ∈ range j, upOr1 (shortcutStep^[i] n)) * n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, prod_range_succ, Function.iterate_succ_apply']
    have hs := one_step (shortcutStep^[j] n)
    calc 2 ^ (j + 1) * ((∏ i ∈ range j, oddOr1 (shortcutStep^[i] n)) *
          oddOr1 (shortcutStep^[j] n)) * shortcutStep (shortcutStep^[j] n)
        = (2 ^ j * (∏ i ∈ range j, oddOr1 (shortcutStep^[i] n))) *
          (2 * oddOr1 (shortcutStep^[j] n) * shortcutStep (shortcutStep^[j] n)) := by ring
      _ = (2 ^ j * (∏ i ∈ range j, oddOr1 (shortcutStep^[i] n))) *
          (upOr1 (shortcutStep^[j] n) * shortcutStep^[j] n) := by rw [hs]
      _ = upOr1 (shortcutStep^[j] n) *
          (2 ^ j * (∏ i ∈ range j, oddOr1 (shortcutStep^[i] n)) * shortcutStep^[j] n) := by ring
      _ = upOr1 (shortcutStep^[j] n) * ((∏ i ∈ range j, upOr1 (shortcutStep^[i] n)) * n) := by
          rw [ih]
      _ = (∏ i ∈ range j, upOr1 (shortcutStep^[i] n)) * upOr1 (shortcutStep^[j] n) * n := by
          ring

theorem oddOr1_pos (x : ℕ) : 0 < oddOr1 x := by
  unfold oddOr1
  split_ifs with h
  · omega
  · omega

theorem log_term (x : ℕ) :
    Real.log (upOr1 x) - Real.log (oddOr1 x) - (x % 2 : ℕ) * Real.log 3 ≤
      if x % 2 = 1 then 1 / (3 * (x : ℝ)) else 0 := by
  unfold upOr1 oddOr1
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have h1 : ¬ (x % 2 = 1) := by omega
    rw [if_neg h1, if_neg h1, if_neg h1, h]
    simp
  · rw [if_pos h, if_pos h, if_pos h, h]
    have hx : (0 : ℝ) < x := by
      have : 0 < x := by omega
      exact_mod_cast this
    push_cast
    have e : Real.log ((3 * (x : ℝ) + 1) / (3 * x)) =
        Real.log (3 * (x : ℝ) + 1) - Real.log x - Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
      ring
    have := Real.log_le_sub_one_of_pos (x := (3 * (x : ℝ) + 1) / (3 * x)) (by positivity)
    have e2 : (3 * (x : ℝ) + 1) / (3 * x) - 1 = 1 / (3 * x) := by field_simp; ring
    linarith

/-- **`Λ ≤ ∑ 1/(3 x_i)` on a cycle.** -/
theorem lam_le_sum {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (hm : 0 < m) :
    (S : ℝ) * Real.log 2 - (oddBefore m S : ℝ) * Real.log 3 ≤
      ∑ i ∈ range S, (if shortcutStep^[i] m % 2 = 1 then 1 / (3 * (shortcutStep^[i] m : ℝ))
        else 0) := by
  have h := prod_formula m S
  rw [hcyc] at h
  have h' : 2 ^ S * (∏ i ∈ range S, oddOr1 (shortcutStep^[i] m)) =
      ∏ i ∈ range S, upOr1 (shortcutStep^[i] m) := Nat.eq_of_mul_eq_mul_right hm h
  have hR : ((2 ^ S * (∏ i ∈ range S, oddOr1 (shortcutStep^[i] m)) : ℕ) : ℝ) =
      ((∏ i ∈ range S, upOr1 (shortcutStep^[i] m) : ℕ) : ℝ) := by rw [h']
  push_cast at hR
  have hpos : ∀ i ∈ range S, (0 : ℝ) < (oddOr1 (shortcutStep^[i] m) : ℝ) := fun i _ => by
    exact_mod_cast oddOr1_pos _
  have hupos : ∀ i ∈ range S, (0 : ℝ) < (upOr1 (shortcutStep^[i] m) : ℝ) := fun i _ => by
    have : 0 < upOr1 (shortcutStep^[i] m) := by
      unfold upOr1
      split_ifs <;> omega
    exact_mod_cast this
  have hlog := congrArg Real.log hR
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun i hi => (hpos i hi).ne')),
    Real.log_pow, Real.log_prod (fun i hi => (hpos i hi).ne'),
    Real.log_prod (fun i hi => (hupos i hi).ne')] at hlog
  have hK : (oddBefore m S : ℝ) = ∑ i ∈ range S, ((shortcutStep^[i] m % 2 : ℕ) : ℝ) := by
    show ((∑ i ∈ range S, shortcutStep^[i] m % 2 : ℕ) : ℝ) = _
    exact Nat.cast_sum _ _
  rw [hK, sum_mul]
  have hterm := fun i => log_term (shortcutStep^[i] m)
  have hsum := sum_le_sum (s := range S) (fun i _ => hterm i)
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  linarith

end CollatzConjecture.CycleOddProduct
