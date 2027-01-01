import Mathlib

/-!
# Lower bound for the cycle-equation sum

`∑_(j<k) 3^(k-(j+1)) 2^j + 2^k = 3^k`, and if every `e_i ≥ 1` then
`∑_(j<k) 3^(k-(j+1)) 2^j ≤ ∑_(j<k) 3^(k-(j+1)) 2^(E_j)` with `E_j = ∑_(i<j) e_i`.
So the sum in `OrbitCycleEquation.cycle_eq` is at least `3^k - 2^k`.
-/

namespace CollatzConjecture.CycleSumLowerBound

open Finset

theorem geom (k : ℕ) : ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ j + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h : ∑ j ∈ range k, 3 ^ (k + 1 - (j + 1)) * 2 ^ j =
        3 * ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [show k + 1 - (j + 1) = (k - (j + 1)) + 1 by omega, pow_succ]
      ring
    rw [h, show k + 1 - (k + 1) = 0 by omega, pow_zero, one_mul, pow_succ, pow_succ]
    omega

theorem sum_ge {e : ℕ → ℕ} (he : ∀ i, 1 ≤ e i) (k : ℕ) :
    ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ j ≤
      ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e i) := by
  apply sum_le_sum
  intro j _
  have hj : j ≤ ∑ i ∈ range j, e i := by
    have := sum_le_sum (s := range j) (fun i _ => he i)
    simpa using this
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)

theorem lower {e : ℕ → ℕ} (he : ∀ i, 1 ≤ e i) (k : ℕ) :
    3 ^ k ≤ ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e i) + 2 ^ k := by
  have := sum_ge he k
  have := geom k
  omega

end CollatzConjecture.CycleSumLowerBound
