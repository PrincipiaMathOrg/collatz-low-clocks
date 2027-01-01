import Mathlib

/-!
# Sharp continued-fraction wrap bound for nontrivial Collatz cycles

Formalizes the exact arithmetic consequences of the sharpened wrap bound
`r^2 < (a_{n+1} + 1 + 1/a_n) / (3 * Real.log 2)` (improving `(a_{n+1} + 2) / (3 * Real.log 2)`):

1. Whenever `a_{n+1} ≤ 6` and `a_n ≥ 1`, any natural `r` satisfying the wrap bound has `r ≤ 1`
   (no wrapping around the convergent).
2. Whenever `a_{n+1} = 1` and `a_n ≥ 13`, any natural `r` satisfying the wrap bound has `r = 0`
   (automatic elimination of the convergent).
3. Both follow using only the weak bound `693/1000 < Real.log 2` (from `Real.log_two_gt_d9`).

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace CycleWrapBoundSharp

open Real

theorem log_two_gt_693 : (693 : ℝ) / 1000 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- If `a_{n+1} ≤ 6` and `a_n ≥ 1`, then `(a_{n+1} + 1 + 1/a_n) / (3 * log 2) < 4`, so `r ≤ 1`. -/
theorem no_wrap_of_next_le_six {r a_next a_curr : ℕ}
    (hnext : a_next ≤ 6) (hcurr : 1 ≤ a_curr)
    (hwrap : (r : ℝ) ^ 2 < ((a_next : ℝ) + 1 + 1 / (a_curr : ℝ)) / (3 * Real.log 2)) :
    r ≤ 1 := by
  have hlog := log_two_gt_693
  have hden : (0 : ℝ) < 3 * Real.log 2 := by linarith
  have hinv : (1 : ℝ) / (a_curr : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (a_curr : ℝ) := by exact_mod_cast hcurr
    exact div_le_one_of_le₀ this (by positivity)
  have hnum : (a_next : ℝ) + 1 + 1 / (a_curr : ℝ) ≤ 8 := by
    have : (a_next : ℝ) ≤ 6 := by exact_mod_cast hnext
    linarith
  have hlt4 : (r : ℝ) ^ 2 < 4 := by
    have hfrac : ((a_next : ℝ) + 1 + 1 / (a_curr : ℝ)) / (3 * Real.log 2) < 4 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact lt_trans hwrap hfrac
  by_contra hgt
  have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
  nlinarith

/-- If `a_{n+1} = 1` and `a_n ≥ 13`, then `(a_{n+1} + 1 + 1/a_n) / (3 * log 2) < 1`, so `r = 0`. -/
theorem kill_of_one_and_ge_thirteen {r a_curr : ℕ}
    (hcurr : 13 ≤ a_curr)
    (hwrap : (r : ℝ) ^ 2 < ((1 : ℝ) + 1 + 1 / (a_curr : ℝ)) / (3 * Real.log 2)) :
    r = 0 := by
  have hlog := log_two_gt_693
  have hden : (0 : ℝ) < 3 * Real.log 2 := by linarith
  have hinv : (1 : ℝ) / (a_curr : ℝ) ≤ 1 / 13 := by
    have : (13 : ℝ) ≤ (a_curr : ℝ) := by exact_mod_cast hcurr
    exact one_div_le_one_div_of_le (by norm_num) this
  have hlt1 : (r : ℝ) ^ 2 < 1 := by
    have hfrac : ((1 : ℝ) + 1 + 1 / (a_curr : ℝ)) / (3 * Real.log 2) < 1 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact lt_trans hwrap hfrac
  by_contra hne
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  nlinarith

end CycleWrapBoundSharp
