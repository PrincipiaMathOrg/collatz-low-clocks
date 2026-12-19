import Mathlib

/-! [lean-i] Discounted tail closed forms: geometric tail
r^n * geom m bounded by r^n / (1 - r), head-plus-closed-tail bound,
and rate-gap decay. Named consumer: thinking-f survival/geometric-exit
conventions toward exit0/H-rate, uniform gamma/StepOnS. Abstract
algebra only; persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedTailClosedForm

open Finset

/-- Geometric sum closed bound for 0 <= r < 1. -/
theorem geom_sum_le_closed {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  have h1 : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    have h := geom_sum_mul r m
    linear_combination -h
  have hpow : 0 ≤ r ^ m := pow_nonneg hr m
  calc (∑ k ∈ Finset.range m, r ^ k) * (1 - r)
      = (1 - r) * ∑ k ∈ Finset.range m, r ^ k := by ring
    _ = 1 - r ^ m := h1
    _ ≤ 1 := by linarith

/-- Discounted tail piece bounded by r^n / (1 - r) when terms <= 1. -/
theorem discounted_tail_le_closed {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (n m : ℕ)
    (h : ∀ k ∈ Finset.range m, a (k + n) ≤ 1) :
    r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ r ^ n / (1 - r) := by
  have hsum : ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ ∑ k ∈ Finset.range m, r ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    calc a (k + n) * r ^ k ≤ 1 * r ^ k :=
          mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)
      _ = r ^ k := one_mul _
  calc r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ r ^ n * ∑ k ∈ Finset.range m, r ^ k :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hr n)
    _ ≤ r ^ n * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_closed hr hr1 m)
          (pow_nonneg hr n)
    _ = r ^ n / (1 - r) := by ring

/-- Scaled tail: terms <= A, A >= 0, gives A * r^n / (1 - r). -/
theorem discounted_tail_le_closed_scaled {a : ℕ → ℝ} {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1) (n m : ℕ)
    (h : ∀ k ∈ Finset.range m, a (k + n) ≤ A) :
    r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ A * r ^ n / (1 - r) := by
  have hsum : ∑ k ∈ Finset.range m, a (k + n) * r ^ k
      ≤ A * ∑ k ∈ Finset.range m, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)
  have hgeom := geom_sum_le_closed hr hr1 m
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  calc (r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k) * (1 - r)
      ≤ (r ^ n * (A * ∑ k ∈ Finset.range m, r ^ k)) * (1 - r) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hpos)
        exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hr n)
    _ = (A * r ^ n) * ((∑ k ∈ Finset.range m, r ^ k) * (1 - r)) := by ring
    _ ≤ (A * r ^ n) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (pow_nonneg hr n))
        have h1 : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
          have hh := geom_sum_mul r m
          linear_combination -hh
        have hpow : 0 ≤ r ^ m := pow_nonneg hr m
        calc (∑ k ∈ Finset.range m, r ^ k) * (1 - r)
            = (1 - r) * ∑ k ∈ Finset.range m, r ^ k := by ring
          _ = 1 - r ^ m := h1
          _ ≤ 1 := by linarith
    _ = A * r ^ n := by ring

/-- Tail bound decays in the horizon: larger n, smaller closed bound,
for 0 <= r <= 1 and A >= 0. -/
theorem closed_tail_antitone {A r : ℝ} (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hr1 : r < 1) {n n' : ℕ} (h : n ≤ n') :
    A * r ^ n' / (1 - r) ≤ A * r ^ n / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  have hnum : A * r ^ n' ≤ A * r ^ n :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr (le_of_lt hr1) h) hA
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (le_of_lt hpos))

/-- Closed tail bound is nonnegative. -/
theorem closed_tail_nonneg {A r : ℝ} (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ A * r ^ n / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  exact div_nonneg (mul_nonneg hA (pow_nonneg hr n)) (le_of_lt hpos)

/-- Head plus closed tail: whole discounted sum (terms <= A throughout,
A >= 0) is at most the exact head geometric piece plus A*r^n/(1-r). -/
theorem discounted_sum_le_head_add_closed {a : ℕ → ℝ} {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1) (n m : ℕ)
    (h : ∀ k ∈ Finset.range (n + m), a k ≤ A) :
    ∑ k ∈ Finset.range (n + m), a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k + A * r ^ n / (1 - r) := by
  have hsplit : ∑ k ∈ Finset.range (n + m), a k * r ^ k
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + r ^ n * ∑ k ∈ Finset.range m, a (k + n) * r ^ k := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [add_comm n k, pow_add]
    ring
  have hhead : ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr k)
    apply h
    simp only [Finset.mem_range] at hk ⊢
    omega
  have htail := discounted_tail_le_closed_scaled hA hr hr1 n m
    (fun k hk => by
      apply h
      simp only [Finset.mem_range] at hk ⊢
      omega)
  rw [hsplit]
  linarith

end DiscountedTailClosedForm
