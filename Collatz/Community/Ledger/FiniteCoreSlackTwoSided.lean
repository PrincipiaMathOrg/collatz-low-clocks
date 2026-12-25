import Mathlib

/- Finite-core slack two-sided bounds (lean-f prep,
   Image landed 4319bd9a).
   Consumer: Ellison finite core / slack finite checks : signed window totals are controlled
   by absolute totals, and indices bad in absolute value
   split into the two one-sided bad sets. Abstract
   rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTwoSided

open Finset

/-- A signed window total is at most the absolute total
    in absolute value. -/
theorem abs_sum_le_sum_abs (f : ℕ → ℚ) (s : Finset ℕ) :
    |∑ k ∈ s, f k| ≤ ∑ k ∈ s, |f k| :=
  Finset.abs_sum_le_sum_abs f s

/-- A signed window total is at most the absolute total. -/
theorem sum_le_sum_abs (f : ℕ → ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, f k) ≤ ∑ k ∈ s, |f k| :=
  le_trans (le_abs_self _)
    (Finset.abs_sum_le_sum_abs f s)

/-- The negative signed total is at most the absolute
    total. -/
theorem neg_sum_le_sum_abs (f : ℕ → ℚ) (s : Finset ℕ) :
    -(∑ k ∈ s, f k) ≤ ∑ k ∈ s, |f k| :=
  le_trans (neg_le_abs _)
    (Finset.abs_sum_le_sum_abs f s)

/-- Indices bad in absolute value are exactly the union
    of the two one-sided bad sets, for a nonnegative
    threshold. -/
theorem filter_abs_bad_eq_union (f : ℕ → ℚ) (u : ℚ)
    (hu : 0 ≤ u) (s : Finset ℕ) :
    s.filter (fun k => u < |f k|)
      = s.filter (fun k => u < f k)
        ∪ s.filter (fun k => f k < -u) := by
  have key : ∀ k : ℕ,
      (u < |f k|) ↔ (u < f k ∨ f k < -u) := by
    intro k
    by_cases h : 0 ≤ f k
    · rw [abs_of_nonneg h]
      constructor
      · intro hku
        exact Or.inl hku
      · rintro (hku | hku)
        · exact hku
        · linarith
    · have hlt : f k < 0 := lt_of_not_ge h
      rw [abs_of_neg hlt]
      constructor
      · intro hku
        exact Or.inr (by linarith)
      · rintro (hku | hku)
        · linarith
        · linarith
  ext k
  simp only [Finset.mem_filter, Finset.mem_union, key k]
  tauto

/-- The two one-sided bad sets are disjoint for a
    nonnegative threshold. -/
theorem disjoint_bad_bad_neg (f : ℕ → ℚ) (u : ℚ)
    (hu : 0 ≤ u) (s : Finset ℕ) :
    Disjoint (s.filter (fun k => u < f k))
      (s.filter (fun k => f k < -u)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have h1 := (Finset.mem_filter.mp hk1).2
  have h2 := (Finset.mem_filter.mp hk2).2
  linarith

/-- Absolute bad count is the sum of the two one-sided
    bad counts. -/
theorem card_abs_bad_eq_add (f : ℕ → ℚ) (u : ℚ)
    (hu : 0 ≤ u) (s : Finset ℕ) :
    (s.filter (fun k => u < |f k|)).card
      = (s.filter (fun k => u < f k)).card
        + (s.filter (fun k => f k < -u)).card := by
  rw [filter_abs_bad_eq_union f u hu s,
    Finset.card_union_of_disjoint
      (disjoint_bad_bad_neg f u hu s)]

/-- Absolute total budget from a pointwise bound. -/
theorem sum_abs_le_card_mul (f : ℕ → ℚ) (u : ℚ)
    (s : Finset ℕ)
    (hf : ∀ k ∈ s, |f k| ≤ u) :
    (∑ k ∈ s, |f k|) ≤ s.card * u := by
  calc (∑ k ∈ s, |f k|) ≤ ∑ _k ∈ s, u :=
        Finset.sum_le_sum hf
    _ = s.card * u := by
        rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackTwoSided
