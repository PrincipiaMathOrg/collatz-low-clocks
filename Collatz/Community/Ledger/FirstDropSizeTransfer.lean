import Mathlib

/-!
# Exact `Nat.size` after the terminal lift (n-8550506bd7, part lean-02a6bd1768a6)

For the lifted source `n = n_* + 9·2^P·(z₀ + 2^t q)` with `0 ≤ z₀ < 2^t`, `q ≥ 1`, and
`n_* < 2^(P+t)` (true for all large `t`, `n_*` being fixed by the chart and prefix):

* `size_bounds`: `P+t+4 ≤ Nat.size n ≤ P+t+Nat.size (9 (q+1))`.
* `drop_after_cutoff`: if the terminal drop is at clock `P+t+j` with
  `Nat.size (9 (q+1)) < j ≤ 13`, then it lies strictly after the cutoff `Nat.size n` and at most
  nine steps after it.

Only `9 (q+1) < 2^Nat.size (9 (q+1))` is used for the upper bound, so `9 (q+1)` need not avoid
powers of two.
-/

namespace CollatzConjecture.FirstDropSizeTransfer

theorem size_bounds {ns P t z q : ℕ} (hn : ns < 2 ^ (P + t)) (hz : z < 2 ^ t) (hq : 1 ≤ q) :
    P + t + 4 ≤ (ns + 9 * 2 ^ P * (z + 2 ^ t * q)).size ∧
      (ns + 9 * 2 ^ P * (z + 2 ^ t * q)).size ≤ P + t + (9 * (q + 1)).size := by
  have hX : 0 < 2 ^ P := by positivity
  have hXY : 2 ^ (P + t) = 2 ^ P * 2 ^ t := pow_add 2 P t
  have hs : 9 * (q + 1) < 2 ^ (9 * (q + 1)).size := Nat.lt_size_self _
  have hq' : 2 ^ P * 2 ^ t ≤ 2 ^ P * 2 ^ t * q := Nat.le_mul_of_pos_right _ hq
  have hz' : 2 ^ P * z < 2 ^ P * 2 ^ t := Nat.mul_lt_mul_of_pos_left hz hX
  have hs' : 2 ^ P * 2 ^ t * (9 * (q + 1) + 1) ≤ 2 ^ P * 2 ^ t * 2 ^ (9 * (q + 1)).size :=
    Nat.mul_le_mul_left _ hs
  constructor
  · show P + t + 3 < _
    refine Nat.lt_size.2 ?_
    rw [pow_add, hXY]
    nlinarith
  · refine Nat.size_le.2 ?_
    rw [pow_add, hXY]
    rw [hXY] at hn
    nlinarith

/-- The terminal drop lies one to nine steps after the exact size cutoff. -/
theorem drop_after_cutoff {ns P t z q j : ℕ} (hn : ns < 2 ^ (P + t)) (hz : z < 2 ^ t)
    (hq : 1 ≤ q) (hj : (9 * (q + 1)).size < j) (hj13 : j ≤ 13) :
    (ns + 9 * 2 ^ P * (z + 2 ^ t * q)).size < P + t + j ∧
      P + t + j ≤ (ns + 9 * 2 ^ P * (z + 2 ^ t * q)).size + 9 := by
  obtain ⟨lo, hi⟩ := size_bounds hn hz hq
  omega

end CollatzConjecture.FirstDropSizeTransfer
