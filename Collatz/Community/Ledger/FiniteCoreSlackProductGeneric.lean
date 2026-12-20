import Mathlib

/- Finite-core slack product budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackScaleGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   products, squares, and absolute values of finite
   block totals. Abstract rational algebra only; no
   external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackProductGeneric

open Finset

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ} {a : ι → ℚ} {b : κ → ℚ}

/-- Product of finite totals is the double total of products. -/
theorem sum_mul_sum_eq :
    (∑ i ∈ s, a i) * ∑ j ∈ t, b j
      = ∑ i ∈ s, ∑ j ∈ t, a i * b j :=
  Finset.sum_mul_sum s t a b

/-- Nonnegative totals under budgets multiply under the product budget. -/
theorem prod_le {x y : ℚ}
    (ha : ∑ i ∈ s, a i ≤ x) (hb : ∑ j ∈ t, b j ≤ y)
    (h0b : 0 ≤ ∑ j ∈ t, b j) (h0x : 0 ≤ x) :
    (∑ i ∈ s, a i) * ∑ j ∈ t, b j ≤ x * y :=
  mul_le_mul ha hb h0b h0x

/-- Total of nonnegative blocks is nonnegative. -/
theorem sum_nonneg_of_nonneg (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, a i :=
  Finset.sum_nonneg h

/-- Total of positive blocks over a nonempty family is positive. -/
theorem sum_pos_of_pos (hs : s.Nonempty)
    (h : ∀ i ∈ s, 0 < a i) :
    0 < ∑ i ∈ s, a i :=
  Finset.sum_pos h hs

/-- Square of a finite total is nonnegative. -/
theorem sq_sum_nonneg : 0 ≤ (∑ i ∈ s, a i) ^ 2 :=
  sq_nonneg _

/-- Total of squared blocks is nonnegative. -/
theorem sum_sq_nonneg : 0 ≤ ∑ i ∈ s, a i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (a i)

/-- Absolute total is bounded by total of absolute blocks. -/
theorem abs_sum_le : |∑ i ∈ s, a i| ≤ ∑ i ∈ s, |a i| :=
  Finset.abs_sum_le_sum_abs a s

/-- Pointwise absolute budgets bound the absolute total. -/
theorem abs_sum_le_budget {x : ℚ}
    (h : ∑ i ∈ s, |a i| ≤ x) :
    |∑ i ∈ s, a i| ≤ x :=
  le_trans (Finset.abs_sum_le_sum_abs a s) h

end Collatz.Community.Ledger.FiniteCoreSlackProductGeneric
