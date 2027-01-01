import Mathlib

/- Finite-core slack deficit budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackDeficitGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Deficit below a threshold totals nonnegative. -/
theorem sum_deficit_nonneg (c : ℚ) :
    0 ≤ ∑ i ∈ s, max (c - a i) 0 :=
  Finset.sum_nonneg fun i _ => le_max_right _ _

/-- Blocks at or above the threshold have zero deficit total. -/
theorem sum_deficit_eq_zero {c : ℚ}
    (h : ∀ i ∈ s, c ≤ a i) :
    ∑ i ∈ s, max (c - a i) 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [max_eq_right (sub_nonpos.mpr (h i hi))]

/-- Blocks at or below the threshold deficit by their difference. -/
theorem sum_deficit_eq_sum_sub {c : ℚ}
    (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, max (c - a i) 0 = ∑ i ∈ s, (c - a i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [max_eq_left (sub_nonneg.mpr (h i hi))]

/-- Deficit is antitone in the blocks. -/
theorem sum_deficit_antitone (c : ℚ)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, max (c - b i) 0
      ≤ ∑ i ∈ s, max (c - a i) 0 :=
  Finset.sum_le_sum fun i hi =>
    max_le_max (sub_le_sub_left (h i hi) c) (le_refl 0)

/-- Raising the threshold does not lower deficit. -/
theorem sum_deficit_mono {c d : ℚ} (h : c ≤ d) :
    ∑ i ∈ s, max (c - a i) 0
      ≤ ∑ i ∈ s, max (d - a i) 0 :=
  Finset.sum_le_sum fun i _ =>
    max_le_max (sub_le_sub_right h (a i)) (le_refl 0)

/-- Pointwise caps on deficit bound the deficit total. -/
theorem sum_deficit_le_budget {c : ℚ}
    (h : ∀ i ∈ s, max (c - a i) 0 ≤ x i) :
    ∑ i ∈ s, max (c - a i) 0 ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Deficit total is at most the absolute-difference total. -/
theorem sum_deficit_le_sum_abs (c : ℚ) :
    ∑ i ∈ s, max (c - a i) 0
      ≤ ∑ i ∈ s, |c - a i| :=
  Finset.sum_le_sum fun i _ =>
    max_le (le_abs_self _) (abs_nonneg _)

/-- Constant deficit totals count times the constant deficit. -/
theorem sum_deficit_const_eq (c d : ℚ) :
    ∑ _i ∈ s, max (c - d) 0
      = s.card * max (c - d) 0 := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackDeficitGeneric
