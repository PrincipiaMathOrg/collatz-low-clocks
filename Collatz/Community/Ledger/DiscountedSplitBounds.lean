import Mathlib

/-! [lean-i] Discounted split bounds: head/tail split of a discounted
sum at horizon n, tail domination, and the resulting two-piece bound.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedSplitBounds

open Finset

/-- Head/tail split of a discounted sum. -/
theorem discounted_sum_split {a : ℕ → ℝ} {r : ℝ} (n m : ℕ) :
    ∑ k ∈ Finset.range (n + m), a k * r ^ k
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm n k, pow_add]
  ring

/-- Tail domination by A times the shifted geometric sum. -/
theorem discounted_tail_le {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n m : ℕ) (h : ∀ k ∈ Finset.range m, a (k + n) ≤ A) :
    r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ A * (r ^ n * ∑ k ∈ Finset.range m, r ^ k) := by
  have hsum : ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ A * ∑ k ∈ Finset.range m, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)
  calc r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ r ^ n * (A * ∑ k ∈ Finset.range m, r ^ k) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hr n)
    _ = A * (r ^ n * ∑ k ∈ Finset.range m, r ^ k) := by ring

/-- Two-piece bound for a discounted sum with a k <= A throughout. -/
theorem discounted_sum_le_two_piece {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n m : ℕ) (h : ∀ k ∈ Finset.range (n + m), a k ≤ A) :
    ∑ k ∈ Finset.range (n + m), a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k
        + A * (r ^ n * ∑ k ∈ Finset.range m, r ^ k) := by
  rw [discounted_sum_split]
  have hhead : ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr k)
    apply h
    simp only [Finset.mem_range] at hk ⊢
    omega
  have htail := discounted_tail_le hr n m (fun k hk => by
    apply h
    simp only [Finset.mem_range] at hk ⊢
    omega)
  linarith

/-- The tail piece is nonnegative for nonnegative terms and r >= 0. -/
theorem discounted_tail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n m : ℕ) :
    0 ≤ r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k := by
  apply mul_nonneg (pow_nonneg hr n)
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha _) (pow_nonneg hr k)

/-- Head is at most the whole sum, via the split (nonnegative terms). -/
theorem discounted_head_le_total {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n m : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range (n + m), a k * r ^ k := by
  rw [discounted_sum_split]
  have h := discounted_tail_nonneg hr ha n m
  linarith

/-- Geometric split: geom (n+m) = geom n + r^n * geom m. -/
theorem geom_sum_split {r : ℝ} (n m : ℕ) :
    ∑ k ∈ Finset.range (n + m), r ^ k
      = (∑ k ∈ Finset.range n, r ^ k)
        + r ^ n * ∑ k ∈ Finset.range m, r ^ k := by
  have h := discounted_sum_split (a := fun _ => (1 : ℝ)) (r := r) n m
  simpa using h

end DiscountedSplitBounds
