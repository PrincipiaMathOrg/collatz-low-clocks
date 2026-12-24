import Mathlib

/- Finite-core slack excess budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackExcessGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Excess over a threshold totals nonnegative. -/
theorem sum_excess_nonneg (c : ℚ) :
    0 ≤ ∑ i ∈ s, max (a i - c) 0 :=
  Finset.sum_nonneg fun i _ => le_max_right _ _

/-- Blocks at or below the threshold have zero excess total. -/
theorem sum_excess_eq_zero {c : ℚ}
    (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, max (a i - c) 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [max_eq_right (sub_nonpos.mpr (h i hi))]

/-- Blocks at or above the threshold excess by their difference. -/
theorem sum_excess_eq_sum_sub {c : ℚ}
    (h : ∀ i ∈ s, c ≤ a i) :
    ∑ i ∈ s, max (a i - c) 0 = ∑ i ∈ s, (a i - c) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [max_eq_left (sub_nonneg.mpr (h i hi))]

/-- Excess is monotone in the blocks. -/
theorem sum_excess_mono (c : ℚ)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, max (a i - c) 0
      ≤ ∑ i ∈ s, max (b i - c) 0 :=
  Finset.sum_le_sum fun i hi =>
    max_le_max (sub_le_sub_right (h i hi) c) (le_refl 0)

/-- Raising the threshold does not raise excess. -/
theorem sum_excess_antitone {c d : ℚ} (h : c ≤ d) :
    ∑ i ∈ s, max (a i - d) 0
      ≤ ∑ i ∈ s, max (a i - c) 0 :=
  Finset.sum_le_sum fun i _ =>
    max_le_max (sub_le_sub_left h (a i)) (le_refl 0)

/-- Pointwise caps on excess bound the excess total. -/
theorem sum_excess_le_budget {c : ℚ}
    (h : ∀ i ∈ s, max (a i - c) 0 ≤ x i) :
    ∑ i ∈ s, max (a i - c) 0 ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Excess total is at most the absolute-difference total. -/
theorem sum_excess_le_sum_abs (c : ℚ) :
    ∑ i ∈ s, max (a i - c) 0
      ≤ ∑ i ∈ s, |a i - c| :=
  Finset.sum_le_sum fun i _ =>
    max_le (le_abs_self _) (abs_nonneg _)

/-- Constant excess totals count times the constant excess. -/
theorem sum_excess_const_eq (c d : ℚ) :
    ∑ _i ∈ s, max (c - d) 0
      = s.card * max (c - d) 0 := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackExcessGeneric
