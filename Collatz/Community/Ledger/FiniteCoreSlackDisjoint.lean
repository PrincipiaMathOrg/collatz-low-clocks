import Mathlib

/- Finite-core slack disjoint unions (lean-f prep,
   Telescoping landed b7bb72ff).
   Consumer: Ellison finite core / slack finite checks:
   disjoint finite windows add exactly for totals, sizes
   and bad counts, and a window splits into bad and good
   parts. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackDisjoint

open Finset

/-- Disjoint window totals add. -/
theorem sum_union_of_disjoint (f : ℕ → ℚ)
    (s t : Finset ℕ) (h : Disjoint s t) :
    (∑ k ∈ s ∪ t, f k)
      = (∑ k ∈ s, f k) + ∑ k ∈ t, f k :=
  Finset.sum_union h

/-- Disjoint window sizes add. -/
theorem card_union_of_disjoint (s t : Finset ℕ)
    (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card :=
  Finset.card_union_of_disjoint h

/-- Bad counts of disjoint windows add. -/
theorem card_bad_union_of_disjoint (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (h : Disjoint s t) :
    ((s ∪ t).filter (fun k => u < f k)).card
      = (s.filter (fun k => u < f k)).card
        + (t.filter (fun k => u < f k)).card := by
  have h1 : (s ∪ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ t.filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [h1]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h)

/-- Bad totals of disjoint windows add. -/
theorem bad_sum_union_of_disjoint (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (h : Disjoint s t) :
    (∑ k ∈ (s ∪ t).filter (fun k => u < f k), f k)
      = (∑ k ∈ s.filter (fun k => u < f k), f k)
        + ∑ k ∈ t.filter (fun k => u < f k), f k := by
  have h1 : (s ∪ t).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ t.filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [h1]
  exact Finset.sum_union (Finset.disjoint_filter_filter h)

/-- A window total splits into bad and good totals. -/
theorem sum_filter_bad_add_sum_filter_good (f : ℕ → ℚ)
    (u : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => u < f k), f k)
        + (∑ k ∈ s.filter (fun k => ¬ u < f k), f k)
      = ∑ k ∈ s, f k :=
  Finset.sum_filter_add_sum_filter_not s _ f

/-- A window size splits into bad and good counts. -/
theorem card_filter_bad_add_card_filter_good (f : ℕ → ℚ)
    (u : ℚ) (s : Finset ℕ) :
    (s.filter (fun k => u < f k)).card
        + (s.filter (fun k => ¬ u < f k)).card
      = s.card :=
  Finset.card_filter_add_card_filter_not (fun k => u < f k)

/-- For nonnegative slack on the second window, the
    disjoint-union total dominates the first. -/
theorem sum_le_sum_union_of_disjoint_nonneg (f : ℕ → ℚ)
    (s t : Finset ℕ) (h : Disjoint s t)
    (ht : ∀ k ∈ t, 0 ≤ f k) :
    (∑ k ∈ s, f k) ≤ ∑ k ∈ s ∪ t, f k := by
  rw [sum_union_of_disjoint f s t h]
  have h2 : 0 ≤ ∑ k ∈ t, f k :=
    Finset.sum_nonneg ht
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackDisjoint
