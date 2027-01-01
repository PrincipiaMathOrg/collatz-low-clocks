import Mathlib

/- Finite-core slack set-difference budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackSingletonGeneric
   lands). Consumer: Ellison finite core / slack finite
   checks: residual finite block families. Abstract
   rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSdiffGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s t : Finset ι} {a : ι → ℚ}

/-- Residual total is at most the whole total when removed
    blocks are nonnegative. -/
theorem sum_sdiff_le_left
    (h : ∀ i ∈ s, i ∉ s \ t → 0 ≤ a i) :
    ∑ i ∈ s \ t, a i ≤ ∑ i ∈ s, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun i hi his => h i hi his)

/-- Residual total inherits a whole-total budget. -/
theorem sum_sdiff_le_budget {x : ℚ}
    (h : ∀ i ∈ s, i ∉ s \ t → 0 ≤ a i)
    (hx : ∑ i ∈ s, a i ≤ x) :
    ∑ i ∈ s \ t, a i ≤ x :=
  le_trans (sum_sdiff_le_left h) hx

/-- Nonnegative residual blocks have nonnegative total. -/
theorem sum_sdiff_nonneg (h : ∀ i ∈ s \ t, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s \ t, a i :=
  Finset.sum_nonneg h

/-- Positive residual blocks over a nonempty residual are
    positive in total. -/
theorem sum_sdiff_pos (hs : (s \ t).Nonempty)
    (h : ∀ i ∈ s \ t, 0 < a i) :
    0 < ∑ i ∈ s \ t, a i :=
  Finset.sum_pos h hs

/-- Residual block count is at most the whole count. -/
theorem card_sdiff_le : (s \ t).card ≤ s.card :=
  Finset.card_le_card Finset.sdiff_subset

/-- Removing a subfamily subtracts its count. -/
theorem card_sdiff_eq_of_subset (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

/-- Difference from the empty family is the family. -/
theorem sdiff_empty_eq : s \ (∅ : Finset ι) = s :=
  Finset.sdiff_empty

/-- Constant residual blocks total count times constant. -/
theorem sum_sdiff_const (c : ℚ) :
    ∑ _i ∈ s \ t, c = (s \ t).card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackSdiffGeneric
