import Mathlib

/- Finite-core slack square budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSqGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- The square total is nonnegative. -/
theorem sum_sq_nonneg : 0 ≤ ∑ i ∈ s, (a i) ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

/-- A single square is at most the square total. -/
theorem single_sq_le_sum_sq {i : ι} (hi : i ∈ s) :
    (a i) ^ 2 ≤ ∑ j ∈ s, (a j) ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg _) hi

/-- Pointwise square caps bound the square total. -/
theorem sum_sq_le_budget (h : ∀ i ∈ s, (a i) ^ 2 ≤ x i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Negating blocks preserves the square total. -/
theorem sum_sq_neg_eq :
    ∑ i ∈ s, (-a i) ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Constant squares total count times the square. -/
theorem sum_sq_const (c : ℚ) :
    ∑ _i ∈ s, c ^ 2 = s.card * c ^ 2 := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Zero blocks have zero square total. -/
theorem sum_sq_eq_zero (h : ∀ i ∈ s, a i = 0) :
    ∑ i ∈ s, (a i) ^ 2 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i hi]
  norm_num

/-- Pointwise absolute domination bounds square totals. -/
theorem sum_sq_le_sum_sq_of_abs_le
    (h : ∀ i ∈ s, |a i| ≤ |b i|) :
    ∑ i ∈ s, (a i) ^ 2 ≤ ∑ i ∈ s, (b i) ^ 2 :=
  Finset.sum_le_sum fun i hi => by
    calc (a i) ^ 2 = |a i| ^ 2 := (sq_abs _).symm
      _ ≤ |b i| ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
      _ = (b i) ^ 2 := sq_abs _

/-- Self-difference squares total zero. -/
theorem sum_sq_sub_self_eq :
    ∑ i ∈ s, (a i - a i) ^ 2 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  norm_num


end Collatz.Community.Ledger.FiniteCoreSlackSqGeneric
