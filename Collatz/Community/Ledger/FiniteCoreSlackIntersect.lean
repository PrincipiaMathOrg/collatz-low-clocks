import Mathlib

/- Finite-core slack intersection (lean-f prep, do-not-submit
   until FiniteCoreSlackComplement lands). Consumer: Ellison
   finite core / slack finite checks :
   overlapping finite windows satisfy inclusion-exclusion
   for totals, sizes and bad counts. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackIntersect

open Finset

/-- Inclusion-exclusion for window totals. -/
theorem sum_union_add_sum_inter (f : ℕ → ℚ)
    (s t : Finset ℕ) :
    (∑ k ∈ s ∪ t, f k) + (∑ k ∈ s ∩ t, f k)
      = (∑ k ∈ s, f k) + ∑ k ∈ t, f k :=
  Finset.sum_union_inter

/-- Inclusion-exclusion for window sizes. -/
theorem card_union_add_card_inter (s t : Finset ℕ) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
  Finset.card_union_add_card_inter s t

/-- Bad indices of an intersection are the intersection of
    the bad indices. -/
theorem filter_bad_inter (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) :
    (s ∩ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∩ t.filter (fun k => u < f k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Inclusion-exclusion for bad counts. -/
theorem card_bad_union_add_card_bad_inter (f : ℕ → ℚ)
    (u : ℚ) (s t : Finset ℕ) :
    ((s ∪ t).filter (fun k => u < f k)).card
        + ((s ∩ t).filter (fun k => u < f k)).card
      = (s.filter (fun k => u < f k)).card
        + (t.filter (fun k => u < f k)).card := by
  have h1 : (s ∪ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ t.filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [h1, filter_bad_inter]
  exact Finset.card_union_add_card_inter _ _

/-- Inclusion-exclusion for bad totals. -/
theorem bad_sum_union_add_bad_sum_inter (f : ℕ → ℚ)
    (u : ℚ) (s t : Finset ℕ) :
    (∑ k ∈ (s ∪ t).filter (fun k => u < f k), f k)
        + (∑ k ∈ (s ∩ t).filter (fun k => u < f k), f k)
      = (∑ k ∈ s.filter (fun k => u < f k), f k)
        + ∑ k ∈ t.filter (fun k => u < f k), f k := by
  have h1 : (s ∪ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ t.filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [h1, filter_bad_inter]
  exact Finset.sum_union_inter

/-- For nonnegative slack, the intersection total is at
    most each window total. -/
theorem sum_inter_le_left_of_nonneg (f : ℕ → ℚ)
    (s t : Finset ℕ) (hf : ∀ k ∈ s, 0 ≤ f k) :
    (∑ k ∈ s ∩ t, f k) ≤ ∑ k ∈ s, f k :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    (fun k hk _ => hf k hk)

/-- Union total is at most the sum of the window totals
    when the overlap total is nonnegative. -/
theorem sum_union_le_add_of_inter_nonneg (f : ℕ → ℚ)
    (s t : Finset ℕ) (h : 0 ≤ ∑ k ∈ s ∩ t, f k) :
    (∑ k ∈ s ∪ t, f k)
      ≤ (∑ k ∈ s, f k) + ∑ k ∈ t, f k := by
  have hie := sum_union_add_sum_inter f s t
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackIntersect
