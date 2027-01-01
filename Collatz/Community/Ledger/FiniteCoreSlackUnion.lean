import Mathlib

/- Finite-core slack union concatenation (lean-f prep,
   do-not-submit until FiniteCoreSlackShift lands). Consumer:
   Ellison finite core / slack finite checks and
   lean-0906d98fb6c4: disjoint finite windows concatenate
   with additive totals, sizes and bad counts. Abstract
   rational algebra only; no external constant, absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackUnion

open Finset

/-- Total over a disjoint union is the sum of the totals. -/
theorem sum_union_disjoint (f : ℕ → ℚ) (s t : Finset ℕ)
    (h : Disjoint s t) :
    (∑ k ∈ s ∪ t, f k) = (∑ k ∈ s, f k) + ∑ k ∈ t, f k :=
  Finset.sum_union h

/-- Size of a disjoint union is the sum of the sizes. -/
theorem card_union_disjoint (s t : Finset ℕ)
    (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card :=
  Finset.card_union_of_disjoint h

/-- Bad indices over a disjoint union split as a disjoint
    union of the bad indices of each window. -/
theorem filter_bad_union (f : ℕ → ℚ) (u : ℚ) (s t : Finset ℕ) :
    (s ∪ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ t.filter (fun k => u < f k) :=
  Finset.filter_union _ _ _

/-- Bad count over a disjoint union is additive. -/
theorem card_bad_union_disjoint (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (h : Disjoint s t) :
    ((s ∪ t).filter (fun k => u < f k)).card
      = (s.filter (fun k => u < f k)).card
        + (t.filter (fun k => u < f k)).card := by
  rw [filter_bad_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ s) (Finset.filter_subset _ t) h

/-- Bad total over a disjoint union is additive. -/
theorem bad_sum_union_disjoint (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (h : Disjoint s t) :
    (∑ k ∈ (s ∪ t).filter (fun k => u < f k), f k)
      = (∑ k ∈ s.filter (fun k => u < f k), f k)
        + ∑ k ∈ t.filter (fun k => u < f k), f k := by
  rw [filter_bad_union, Finset.sum_union]
  exact Disjoint.mono (Finset.filter_subset _ s) (Finset.filter_subset _ t) h

/-- For nonnegative slack, enlarging the window cannot
    decrease the total. -/
theorem sum_mono_of_nonneg (f : ℕ → ℚ) (s t : Finset ℕ)
    (hst : s ⊆ t) (hf : ∀ k ∈ t, 0 ≤ f k) :
    (∑ k ∈ s, f k) ≤ ∑ k ∈ t, f k :=
  Finset.sum_le_sum_of_subset_of_nonneg hst
    (fun k hk _ => hf k hk)

/-- Budget split: if each disjoint window is within its
    budget, the union is within the sum of the budgets. -/
theorem sum_union_le_of_le (f : ℕ → ℚ) (s t : Finset ℕ)
    (h : Disjoint s t) (bs bt : ℚ)
    (hs : (∑ k ∈ s, f k) ≤ bs)
    (ht : (∑ k ∈ t, f k) ≤ bt) :
    (∑ k ∈ s ∪ t, f k) ≤ bs + bt := by
  rw [sum_union_disjoint f s t h]
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackUnion
