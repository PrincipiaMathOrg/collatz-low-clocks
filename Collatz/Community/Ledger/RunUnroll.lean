import Mathlib

/-!
# Unrolling the run-to-run recursion

Rossi n-5f80078fa9 §4: from `2^(a_j) b_(j+1) = 3^(t_j) b_j + C_j` (with
`a_j = D_j + t_(j+1)`, see `RunRecursion`) one gets, with `J_r = Σ_{j<r} a_j`,
`T_r = Σ_{j<r} t_j`,
`2^(J_r) b_r = 3^(T_r) b_0 + Σ_{j<r} 3^(T_r - T_(j+1)) 2^(J_j) C_j`
(the exponent `T_r - T_(j+1)` written as `Σ_{j<i<r} t_i`).
-/

namespace CollatzConjecture.RunUnroll

open Finset

theorem unroll {a t b C : ℕ → ℕ} (h : ∀ j, 2 ^ a j * b (j + 1) = 3 ^ t j * b j + C j)
    (r : ℕ) :
    2 ^ (∑ j ∈ range r, a j) * b r =
      3 ^ (∑ j ∈ range r, t j) * b 0 +
        ∑ j ∈ range r, 3 ^ (∑ i ∈ Ico (j + 1) r, t i) * 2 ^ (∑ i ∈ range j, a i) * C j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hS : ∑ j ∈ range r, 3 ^ (∑ i ∈ Ico (j + 1) (r + 1), t i) *
          2 ^ (∑ i ∈ range j, a i) * C j =
        3 ^ t r * ∑ j ∈ range r, 3 ^ (∑ i ∈ Ico (j + 1) r, t i) *
          2 ^ (∑ i ∈ range j, a i) * C j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [sum_Ico_succ_top (by omega : j + 1 ≤ r), pow_add]
      ring
    calc 2 ^ (∑ j ∈ range (r + 1), a j) * b (r + 1)
        = 2 ^ (∑ j ∈ range r, a j) * (2 ^ a r * b (r + 1)) := by
          rw [sum_range_succ a r, pow_add]; ring
      _ = 2 ^ (∑ j ∈ range r, a j) * (3 ^ t r * b r + C r) := by rw [h r]
      _ = 3 ^ t r * (2 ^ (∑ j ∈ range r, a j) * b r) + 2 ^ (∑ j ∈ range r, a j) * C r := by
          ring
      _ = 3 ^ t r * (3 ^ (∑ j ∈ range r, t j) * b 0 +
            ∑ j ∈ range r, 3 ^ (∑ i ∈ Ico (j + 1) r, t i) * 2 ^ (∑ i ∈ range j, a i) * C j) +
            2 ^ (∑ j ∈ range r, a j) * C r := by rw [ih]
      _ = 3 ^ (∑ j ∈ range (r + 1), t j) * b 0 +
            (∑ j ∈ range r, 3 ^ (∑ i ∈ Ico (j + 1) (r + 1), t i) *
              2 ^ (∑ i ∈ range j, a i) * C j +
            3 ^ (∑ i ∈ Ico (r + 1) (r + 1), t i) * 2 ^ (∑ i ∈ range r, a i) * C r) := by
          rw [sum_range_succ t r, pow_add, hS, Ico_self, sum_empty, pow_zero, one_mul]
          ring
      _ = _ := by rw [← sum_range_succ (fun j => 3 ^ (∑ i ∈ Ico (j + 1) (r + 1), t i) *
              2 ^ (∑ i ∈ range j, a i) * C j) r]

end CollatzConjecture.RunUnroll
