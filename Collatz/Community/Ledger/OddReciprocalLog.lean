import Mathlib

/-!
# `∑_{i ≤ K} 1/(m + 2i) ≤ 1/m + (1/2) log((m + 2K)/m)`

Step 4 of removing the hypothesis `hlam` (`2^S < 2·3^K`) from the all-`K` corollary
`CycleComplexityRhin.blockComplexity_gt_of_rhin` (paper source n-d0ae4bd635, Corollary 3), following
the `λ` repair of Dingus176 (an auditor for @mali; `work/d176-audit/AUDIT.md`). Combined with the
sorted sum of `CycleOddDistinct`, it gives his bound
`λ ≤ 1/(3 m log 2) + (1/6) log₂(1 + 2(K-1)/m)` (`1/(3 log 2) = 0.4809… ≤ 0.481`).

* `inv_le_log_step`: `1/(y + 2) ≤ (1/2)(log(y + 2) - log y)` for `y > 0` (from `1 - 1/x ≤ log x`).
* `sum_inv_le_log`: for real `m > 0` and every `K`,
  `∑_{i<K+1} 1/(m + 2i) ≤ 1/m + (1/2)(log(m + 2K) - log m)`.

Collatz is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.OddReciprocalLog

open Finset

theorem inv_le_log_step {y : ℝ} (hy : 0 < y) :
    1 / (y + 2) ≤ (1 / 2) * (Real.log (y + 2) - Real.log y) := by
  have hx : 0 < (y + 2) / y := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  rw [Real.log_div (by positivity) hy.ne', inv_div] at h
  have hy2 : (y + 2) ≠ 0 := by positivity
  have e : 1 - y / (y + 2) = 2 / (y + 2) := by
    rw [sub_eq_iff_eq_add, ← add_div, show (2 : ℝ) + y = y + 2 by ring, div_self hy2]
  rw [e] at h
  have e2 : 2 / (y + 2) = 2 * (1 / (y + 2)) := by ring
  rw [e2] at h
  linarith

/-- **Telescoping bound** for the odd ladder `m, m + 2, …, m + 2K`. -/
theorem sum_inv_le_log {m : ℝ} (hm : 0 < m) : ∀ K : ℕ,
    ∑ i ∈ range (K + 1), 1 / (m + 2 * (i : ℝ)) ≤
      1 / m + (1 / 2) * (Real.log (m + 2 * (K : ℝ)) - Real.log m) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hy : 0 < m + 2 * (K : ℝ) := by positivity
    have hstep := inv_le_log_step hy
    have e : m + 2 * ((K + 1 : ℕ) : ℝ) = m + 2 * (K : ℝ) + 2 := by push_cast; ring
    rw [e]
    linarith

end CollatzConjecture.OddReciprocalLog
