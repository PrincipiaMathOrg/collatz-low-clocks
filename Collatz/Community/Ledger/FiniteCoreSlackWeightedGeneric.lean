import Mathlib

/- Finite-core slack weighted budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackAffineGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   nonnegative weights on finite block families. Abstract
   rational algebra only; no external constant, absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackWeightedGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {w a b : ι → ℚ}

/-- Nonnegative weights preserve a pointwise budget in the
    weighted total. -/
theorem weighted_le_budget (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * b i :=
  Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

/-- Weighted total of nonnegative blocks with nonnegative
    weights is nonnegative. -/
theorem weighted_nonneg (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, w i * a i :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (h i hi)

/-- Constant weight pulls out of a weighted total. -/
theorem const_weight_eq (c : ℚ) :
    ∑ i ∈ s, c * a i = c * ∑ i ∈ s, a i :=
  (Finset.mul_sum s a c).symm

/-- Weights summing to one with blocks under a cap give a
    weighted total under the cap. -/
theorem weighted_le_cap {c : ℚ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, w i * a i ≤ c := by
  have h1 : ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * c :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  have h2 : ∑ i ∈ s, w i * c = c := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Weights summing to one with blocks above a floor give a
    weighted total above the floor. -/
theorem cap_le_weighted {c : ℚ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, c ≤ a i) :
    c ≤ ∑ i ∈ s, w i * a i := by
  have h1 : ∑ i ∈ s, w i * c ≤ ∑ i ∈ s, w i * a i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  have h2 : ∑ i ∈ s, w i * c = c := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Zero weights give a zero weighted total. -/
theorem zero_weight_eq :
    ∑ i ∈ s, (0 : ℚ) * a i = 0 := by
  simp

/-- Unit weights give the plain total. -/
theorem one_weight_eq :
    ∑ i ∈ s, (1 : ℚ) * a i = ∑ i ∈ s, a i := by
  simp

/-- Weighted difference total is the difference of weighted
    totals. -/
theorem weighted_sub_eq :
    ∑ i ∈ s, w i * (a i - b i)
      = (∑ i ∈ s, w i * a i) - ∑ i ∈ s, w i * b i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Collatz.Community.Ledger.FiniteCoreSlackWeightedGeneric
