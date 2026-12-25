import Mathlib

/- Finite-core slack half budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackHalfGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Halved blocks total half the plain total. -/
theorem sum_half_eq :
    ∑ i ∈ s, (a i / 2) = (∑ i ∈ s, a i) / 2 := by
  rw [← Finset.sum_div]

/-- Halved nonnegative blocks total nonnegative. -/
theorem sum_half_nonneg (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, (a i / 2) :=
  Finset.sum_nonneg fun i hi =>
    div_nonneg (h i hi) (by norm_num)

/-- Halving preserves a pointwise budget in total. -/
theorem sum_half_mono (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, (a i / 2) ≤ ∑ i ∈ s, (b i / 2) :=
  Finset.sum_le_sum fun i hi =>
    by linarith [h i hi]

/-- Pointwise caps on halved blocks bound their total. -/
theorem sum_half_le_budget
    (h : ∀ i ∈ s, a i / 2 ≤ x i) :
    ∑ i ∈ s, (a i / 2) ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Halved sums add to half the combined total. -/
theorem sum_half_add_eq :
    ∑ i ∈ s, (a i / 2 + b i / 2)
      = ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) / 2 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← add_div]

/-- Halved differences total half the difference of totals. -/
theorem sum_half_sub_eq :
    ∑ i ∈ s, ((a i - b i) / 2)
      = ((∑ i ∈ s, a i) - ∑ i ∈ s, b i) / 2 := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

/-- Constant halves total count times the half. -/
theorem sum_half_const_eq (c : ℚ) :
    ∑ _i ∈ s, (c / 2) = s.card * (c / 2) := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Doubling halved blocks recovers the plain total. -/
theorem sum_two_half_eq :
    ∑ i ∈ s, (2 * (a i / 2)) = ∑ i ∈ s, a i := by
  apply Finset.sum_congr rfl
  intro i _
  ring

end Collatz.Community.Ledger.FiniteCoreSlackHalfGeneric
