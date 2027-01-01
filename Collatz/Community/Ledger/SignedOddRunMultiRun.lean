import Mathlib
import Collatz.Community.Ledger.SignedOddRunBoundCore

/- Signed odd-run deficit, third staged slice (part lean-29cd43b5b7f5).

Multi-run bookkeeping from n-134ebe6494: an odd run of length `r`
starting at signed clock `j` (state `T^[j] u ≠ -1`) has
`r ≤ log₂(|u|+2) + (a-1) j` with `a = log₂ 3`, by combining the
landed odd-run bound `2^r ≤ |T^[j] u + 1|` with the signed growth
bound.  Including a following even step, the next run clock is at
most `a j + L`, `L = 1 + log₂(|u|+2)`.  Iterating that clock
recurrence over `e+1` runs gives the stated envelope
`L * (a^(e+1) - 1) / (a - 1)`, with the run-boundary clocks as an
explicit hypothesis.

NOT established here: the physical run-boundary decomposition of an
actual trajectory (that `b` is reached after `e+1` such clocks with
`e` even steps), StepOnS identification, and any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SignedOddRunMultiRun

open CollatzConjecture.SignedOddRunCore
open CollatzConjecture.SignedOddRunBoundCore

/-- `a = log₂ 3` exceeds `1`. -/
theorem one_lt_logb_two_three : (1 : ℝ) < Real.logb 2 3 := by
  rw [Real.logb]
  exact (one_lt_div (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))

/-- Odd-run length at clock `j`: `r ≤ log₂(|u|+2) + (a-1) j`. -/
theorem odd_run_length_le (u : ℤ) (j r : ℕ)
    (hu : T^[j] u ≠ -1)
    (h : ∀ i < r, ¬ Even (T^[j + i] u)) :
    (r : ℝ) ≤ Real.logb 2 (|(u : ℝ)| + 2)
      + (Real.logb 2 3 - 1) * j := by
  have hodd : ∀ i < r, ¬ Even (T^[i] (T^[j] u)) := by
    intro i hi
    have := h i hi
    rwa [show j + i = i + j from Nat.add_comm j i,
      Function.iterate_add_apply] at this
  have hpow_int := odd_run_pow_le (T^[j] u) r hu hodd
  have hgrowth := abs_iterate_add_one_le u j
  have hdisp : |(T^[j] u : ℝ) + 1| ≤ |(T^[j] u : ℝ)| + 1 := by
    calc |(T^[j] u : ℝ) + 1| ≤ |(T^[j] u : ℝ)| + |(1 : ℝ)| :=
          abs_add_le _ _
      _ = |(T^[j] u : ℝ)| + 1 := by norm_num
  have hpow : (2 : ℝ) ^ r ≤ (3 / 2) ^ j * (|(u : ℝ)| + 2) := by
    have h1 : (2 : ℝ) ^ r ≤ |(T^[j] u : ℝ) + 1| := by
      exact_mod_cast hpow_int
    have h2 : (3 / 2 : ℝ) ^ j * (|(u : ℝ)| + 1)
        ≤ (3 / 2) ^ j * (|(u : ℝ)| + 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [abs_nonneg (u : ℝ)]
    linarith [h1, hdisp, hgrowth, h2]
  have hpos1 : (0 : ℝ) < 2 ^ r := by positivity
  have hpos2 : (0 : ℝ) < (3 / 2) ^ j * (|(u : ℝ)| + 2) := by
    apply mul_pos (by positivity)
    linarith [abs_nonneg (u : ℝ)]
  have hlog := (Real.logb_le_logb (b := (2 : ℝ))
    (by norm_num) hpos1 hpos2).mpr hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, Real.logb_mul (by positivity) (by
      linarith [abs_nonneg (u : ℝ)] : (|(u : ℝ)| + 2) ≠ 0),
    Real.logb_pow, Real.logb_div (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  linarith [hlog]

/-- Next run clock, including a following even step:
`j + r + 1 ≤ a j + L`. -/
theorem next_clock_le (u : ℤ) (j r : ℕ)
    (hu : T^[j] u ≠ -1)
    (h : ∀ i < r, ¬ Even (T^[j + i] u)) :
    (j : ℝ) + r + 1 ≤ Real.logb 2 3 * j
      + (1 + Real.logb 2 (|(u : ℝ)| + 2)) := by
  have := odd_run_length_le u j r hu h
  linarith [this]

/-- Clock recurrence iteration: `x (i+1) ≤ a * x i + L` from
`x 0 ≤ 0` gives `x k ≤ L * (a^k - 1) / (a - 1)`. -/
theorem clock_recurrence_le {a L : ℝ} (ha : 1 < a) (_hL : 0 ≤ L)
    (x : ℕ → ℝ) (hx0 : x 0 ≤ 0)
    (hx : ∀ i, x (i + 1) ≤ a * x i + L) (k : ℕ) :
    x k ≤ L * ((a ^ k - 1) / (a - 1)) := by
  induction k with
  | zero =>
      simp only [pow_zero]
      have : L * ((1 - 1) / (a - 1)) = 0 := by ring
      rw [this]
      exact hx0
  | succ k ih =>
      have ha0 : (0 : ℝ) < a := by linarith
      have hstep : x (k + 1) ≤ a * (L * ((a ^ k - 1) / (a - 1))) + L :=
        le_trans (hx k)
          (by linarith [mul_le_mul_of_nonneg_left ih (le_of_lt ha0)])
      have heq : a * (L * ((a ^ k - 1) / (a - 1))) + L
          = L * ((a ^ (k + 1) - 1) / (a - 1)) := by
        field_simp
        ring
      rwa [heq] at hstep

/-- Stated envelope shape: if clock `b` is reached within `e+1`
run boundaries obeying the next-clock recurrence, then
`b ≤ (1 + log₂(|u|+2)) * (a^(e+1) - 1) / (a - 1)`, `a = log₂ 3`.
The boundary clocks are an explicit hypothesis; the physical
decomposition remains open. -/
theorem stated_envelope_of_clocks (u : ℤ) (b e : ℕ)
    (x : ℕ → ℝ) (hx0 : x 0 ≤ 0)
    (hx : ∀ i, x (i + 1) ≤ Real.logb 2 3 * x i
      + (1 + Real.logb 2 (|(u : ℝ)| + 2)))
    (hb : (b : ℝ) ≤ x (e + 1)) :
    (b : ℝ) ≤ (1 + Real.logb 2 (|(u : ℝ)| + 2))
      * ((Real.logb 2 3 ^ (e + 1) - 1) / (Real.logb 2 3 - 1)) := by
  have hL : (0 : ℝ) ≤ 1 + Real.logb 2 (|(u : ℝ)| + 2) := by
    have h1 : (0 : ℝ) ≤ Real.logb 2 (|(u : ℝ)| + 2) := by
      apply Real.logb_nonneg (by norm_num)
      linarith [abs_nonneg (u : ℝ)]
    linarith
  exact le_trans hb
    (clock_recurrence_le one_lt_logb_two_three hL x hx0 hx (e + 1))

end CollatzConjecture.SignedOddRunMultiRun
