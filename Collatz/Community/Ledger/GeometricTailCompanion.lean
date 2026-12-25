import Mathlib

/-! [lean-i] Exact finite geometric tail identities:
partial sum = (1-r^n)/(1-r), shifted tail = (r^n-r^(n+m))/(1-r),
partial sum plus r^n/(1-r) equals 1/(1-r), tail monotone in its
length, and 1 <= partial sum for r >= 0. Named consumer:
thinking-f survival/geometric-exit conventions toward exit0/H-rate,
uniform gamma/StepOnS. Abstract algebra only; persistence NOT
established. -/

namespace GeometricTailCompanion

open Finset

/-- Telescoping identity for a finite geometric sum. -/
theorem one_sub_mul_geom_sum (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Exact partial geometric sum formula for r ≠ 1. -/
theorem geom_sum_eq {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
  have hne : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff hne]
  rw [mul_comm]
  exact one_sub_mul_geom_sum r n

/-- Partial sum plus the exact remainder r^n/(1-r) is 1/(1-r). -/
theorem geom_sum_add_remainder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) + r ^ n / (1 - r)
      = 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1) n, ← add_div]
  congr 1
  ring

/-- Telescoping identity for a shifted finite geometric tail. -/
theorem one_sub_mul_tail (r : ℝ) (n m : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range m, r ^ (n + k)
      = r ^ n - r ^ (n + m) := by
  have hfactor : ∑ k ∈ Finset.range m, r ^ (n + k)
      = r ^ n * ∑ k ∈ Finset.range m, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [hfactor, ← mul_assoc, mul_comm (1 - r) (r ^ n), mul_assoc,
    one_sub_mul_geom_sum, pow_add]
  ring

/-- Exact shifted geometric tail formula for r ≠ 1. -/
theorem tail_eq {r : ℝ} (hr : r ≠ 1) (n m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ (n + k)
      = (r ^ n - r ^ (n + m)) / (1 - r) := by
  have hne : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff hne, mul_comm]
  exact one_sub_mul_tail r n m

/-- Shifted tails grow with their length for r ≥ 0. -/
theorem tail_mono {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ)
    {m m' : ℕ} (h : m ≤ m') :
    ∑ k ∈ Finset.range m, r ^ (n + k)
      ≤ ∑ k ∈ Finset.range m', r ^ (n + k) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) h)
  · intro k _ _
    exact pow_nonneg hr0 (n + k)

/-- A nonempty partial geometric sum is at least 1 for r ≥ 0. -/
theorem one_le_geom_sum {r : ℝ} (hr0 : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    1 ≤ ∑ k ∈ Finset.range n, r ^ k := by
  have h := Finset.single_le_sum
    (f := fun k => r ^ k)
    (fun k _ => pow_nonneg hr0 k)
    (Finset.mem_range.mpr hn)
  simpa using h

/-- Partial geometric sums are nonnegative for r ≥ 0. -/
theorem geom_sum_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, r ^ k :=
  Finset.sum_nonneg (fun k _ => pow_nonneg hr0 k)

end GeometricTailCompanion
