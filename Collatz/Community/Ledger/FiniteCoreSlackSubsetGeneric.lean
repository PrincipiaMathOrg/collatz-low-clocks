import Mathlib

/- Finite-core slack subfamily budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackSdiffGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   subfamilies of finite block families. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSubsetGeneric

open Finset

variable {ι : Type*} {s t : Finset ι} {a : ι → ℚ}

/-- Subfamily total is at most the whole total when the
    omitted blocks are nonnegative. -/
theorem sum_le_of_subset (hsub : s ⊆ t)
    (h : ∀ i ∈ t, i ∉ s → 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi his => h i hi his)

/-- Subfamily total inherits a whole-total budget. -/
theorem sum_subset_le_budget (hsub : s ⊆ t) {x : ℚ}
    (h : ∀ i ∈ t, i ∉ s → 0 ≤ a i)
    (hx : ∑ i ∈ t, a i ≤ x) :
    ∑ i ∈ s, a i ≤ x :=
  le_trans (sum_le_of_subset hsub h) hx

/-- Equal families have equal totals. -/
theorem sum_eq_of_eq (h : s = t) :
    ∑ i ∈ s, a i = ∑ i ∈ t, a i := by rw [h]

/-- Nonnegative subfamily blocks have nonnegative total. -/
theorem sum_subset_nonneg (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, a i :=
  Finset.sum_nonneg h

/-- Positive subfamily blocks over a nonempty subfamily
    are positive in total. -/
theorem sum_subset_pos (hs : s.Nonempty)
    (h : ∀ i ∈ s, 0 < a i) :
    0 < ∑ i ∈ s, a i :=
  Finset.sum_pos h hs

/-- Subfamily block count is at most the whole count. -/
theorem card_le_of_subset (hsub : s ⊆ t) :
    s.card ≤ t.card :=
  Finset.card_le_card hsub

/-- A pointwise cap bounds a subfamily total by count
    times the cap. -/
theorem sum_subset_le_card_mul {c : ℚ}
    (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, a i ≤ s.card * c := by
  calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, c :=
        Finset.sum_le_sum h
    _ = s.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Constant subfamily blocks total count times constant. -/
theorem sum_subset_const (c : ℚ) :
    ∑ _i ∈ s, c = s.card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackSubsetGeneric
