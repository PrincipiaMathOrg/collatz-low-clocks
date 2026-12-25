import Mathlib

/-!
# Two-level cycles: summing the interval counts in (*) (part 29, §3)

In n-87a4d9ef0f the preceding template is constant on at most `n + 1` rank intervals. If interval
`i` holds at most `N (w_i / m + 1)` endpoints (`TwoLevelWindowCount.interval_count`, `m = 3^n`)
and the spans add to at most `W` (`W = D_0` by `TwoLevelConvex.D_bounds`), then all of them
together number at most `N (W / m + r)`: the right side `N (D_0 / 3^n + n + 1)` of (*).
-/

namespace CollatzConjecture.TwoLevelStar

open Finset

theorem sum_count {r : ℕ} {N m W : ℤ} (hN : 0 ≤ N) (hm : 0 < m) (w c : ℕ → ℤ)
    (hW : ∑ i ∈ range r, w i ≤ W) (hc : ∀ i < r, c i ≤ N * (w i / m + 1)) :
    ∑ i ∈ range r, c i ≤ N * (W / m + r) := by
  have h1 : ∑ i ∈ range r, c i ≤ ∑ i ∈ range r, N * (w i / m + 1) :=
    sum_le_sum (fun i hi => hc i (mem_range.1 hi))
  have h2 : ∑ i ∈ range r, N * (w i / m + 1) = N * (∑ i ∈ range r, w i / m + r) := by
    simp [mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h3 : (∑ i ∈ range r, w i / m) * m ≤ W := by
    rw [sum_mul]
    exact le_trans (sum_le_sum fun i _ => Int.ediv_mul_le (w i) hm.ne') hW
  have h4 : ∑ i ∈ range r, w i / m ≤ W / m := (Int.le_ediv_iff_mul_le hm).2 h3
  rw [h2] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hN)

/-- (*) as a contradiction: if at least `need` retained endpoints must be counted, but the
interval bounds give fewer, the configuration is impossible. -/
theorem star_contra {r : ℕ} {N m W need : ℤ} (hN : 0 ≤ N) (hm : 0 < m) (w c : ℕ → ℤ)
    (hW : ∑ i ∈ range r, w i ≤ W) (hc : ∀ i < r, c i ≤ N * (w i / m + 1))
    (hneed : need ≤ ∑ i ∈ range r, c i) (hlt : N * (W / m + r) < need) : False := by
  have := sum_count hN hm w c hW hc
  linarith

end CollatzConjecture.TwoLevelStar
