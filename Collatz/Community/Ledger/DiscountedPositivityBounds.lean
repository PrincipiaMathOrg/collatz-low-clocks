import Mathlib

/-! [lean-i] Discounted positivity bounds: single-term domination, strict
positivity from one positive term, zero-sum characterisation, constant
positivity, and head-term domination.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedPositivityBounds

open Finset

/-- One nonnegative term is dominated by the whole discounted sum. -/
theorem discounted_single_le_sum {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {k n : ℕ} (hk : k < n) :
    a k * r ^ k ≤ ∑ j ∈ Finset.range n, a j * r ^ j := by
  apply Finset.single_le_sum (f := fun j => a j * r ^ j)
  · intro j _
    exact mul_nonneg (ha j) (pow_nonneg hr j)
  · exact Finset.mem_range.mpr hk

/-- One positive term makes the discounted sum positive. -/
theorem discounted_sum_pos_of_term {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ k, 0 ≤ a k) {k n : ℕ} (hk : k < n) (hak : 0 < a k) :
    0 < ∑ j ∈ Finset.range n, a j * r ^ j := by
  refine lt_of_lt_of_le ?_ (discounted_single_le_sum hr.le ha hk)
  exact mul_pos hak (pow_pos hr k)

/-- A nonnegative discounted sum is zero only if every term is zero. -/
theorem discounted_sum_eq_zero {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {n : ℕ}
    (h : (∑ j ∈ Finset.range n, a j * r ^ j) = 0) :
    ∀ k < n, a k * r ^ k = 0 := by
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.range n) (f := fun j => a j * r ^ j)
    (fun j _ => mul_nonneg (ha j) (pow_nonneg hr j))).mp h
  intro k hk
  exact h2 k (Finset.mem_range.mpr hk)

/-- All-zero summands give a zero discounted sum. -/
theorem discounted_sum_zero_of_zero {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ k, a k = 0) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [ha k, zero_mul]

/-- A positive constant over a nonempty horizon is positive. -/
theorem discounted_const_pos {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) :
    0 < ∑ k ∈ Finset.range n, c * r ^ k := by
  apply Finset.sum_pos
  · intro k _
    exact mul_pos hc (pow_pos hr k)
  · exact ⟨0, Finset.mem_range.mpr hn⟩

/-- The head term is dominated by a nonempty discounted sum. -/
theorem discounted_head_le_sum {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    a 0 ≤ ∑ j ∈ Finset.range (n + 1), a j * r ^ j := by
  have h := discounted_single_le_sum hr ha (k := 0) (n := n + 1)
    (Nat.zero_lt_succ n)
  simpa using h

end DiscountedPositivityBounds
