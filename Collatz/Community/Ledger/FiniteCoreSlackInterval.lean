import Mathlib

/- Finite-core slack interval windows (lean-f prep,
   do-not-submit until FiniteCoreSlackInsertErase lands).
   Consumer: Ellison finite core / slack finite checks : a consecutive index window splits at
   any interior point into two consecutive windows, with
   totals, sizes and bad counts splitting exactly.
   Abstract rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackInterval

open Finset

/-- A consecutive window is the union of its two halves
    at an interior split point. -/
theorem Ico_union_Ico (a m b : ℕ)
    (h1 : a ≤ m) (h2 : m ≤ b) :
    Finset.Ico a m ∪ Finset.Ico m b = Finset.Ico a b := by
  ext k
  simp only [Finset.mem_union, Finset.mem_Ico]
  omega

/-- The two halves of a split window are disjoint. -/
theorem disjoint_Ico_Ico (a m b : ℕ) :
    Disjoint (Finset.Ico a m) (Finset.Ico m b) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have h1 := (Finset.mem_Ico.mp hk1).2
  have h2 := (Finset.mem_Ico.mp hk2).1
  omega

/-- Window total splits at an interior point. -/
theorem sum_Ico_split (f : ℕ → ℚ) (a m b : ℕ)
    (h1 : a ≤ m) (h2 : m ≤ b) :
    (∑ k ∈ Finset.Ico a m, f k)
        + (∑ k ∈ Finset.Ico m b, f k)
      = ∑ k ∈ Finset.Ico a b, f k := by
  rw [← Ico_union_Ico a m b h1 h2,
    Finset.sum_union (disjoint_Ico_Ico a m b)]

/-- Window size splits at an interior point. -/
theorem card_Ico_split (a m b : ℕ)
    (h1 : a ≤ m) (h2 : m ≤ b) :
    (Finset.Ico a m).card + (Finset.Ico m b).card
      = (Finset.Ico a b).card := by
  rw [← Ico_union_Ico a m b h1 h2,
    Finset.card_union_of_disjoint
      (disjoint_Ico_Ico a m b)]

/-- Bad count splits at an interior point. -/
theorem card_bad_Ico_split (f : ℕ → ℚ) (u : ℚ)
    (a m b : ℕ) (h1 : a ≤ m) (h2 : m ≤ b) :
    ((Finset.Ico a m).filter (fun k => u < f k)).card
        + ((Finset.Ico m b).filter (fun k => u < f k)).card
      = ((Finset.Ico a b).filter (fun k => u < f k)).card := by
  have h1u : (Finset.Ico a m ∪ Finset.Ico m b).filter
        (fun k => u < f k)
      = (Finset.Ico a m).filter (fun k => u < f k)
        ∪ (Finset.Ico m b).filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [Ico_union_Ico a m b h1 h2] at h1u
  rw [h1u, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter
    (disjoint_Ico_Ico a m b)

/-- Bad total splits at an interior point. -/
theorem bad_sum_Ico_split (f : ℕ → ℚ) (u : ℚ)
    (a m b : ℕ) (h1 : a ≤ m) (h2 : m ≤ b) :
    (∑ k ∈ (Finset.Ico a m).filter (fun k => u < f k), f k)
        + (∑ k ∈ (Finset.Ico m b).filter
            (fun k => u < f k), f k)
      = ∑ k ∈ (Finset.Ico a b).filter
          (fun k => u < f k), f k := by
  have h1u : (Finset.Ico a m ∪ Finset.Ico m b).filter
        (fun k => u < f k)
      = (Finset.Ico a m).filter (fun k => u < f k)
        ∪ (Finset.Ico m b).filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [Ico_union_Ico a m b h1 h2] at h1u
  rw [h1u, Finset.sum_union]
  exact Finset.disjoint_filter_filter
    (disjoint_Ico_Ico a m b)

/-- A one-index window has that index's slack. -/
theorem sum_Ico_singleton (f : ℕ → ℚ) (a : ℕ) :
    (∑ k ∈ Finset.Ico a (a + 1), f k) = f a := by
  have h : Finset.Ico a (a + 1) = {a} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_singleton]

/-- Budget split over the two halves of a window. -/
theorem sum_Ico_le_of_split_le (f : ℕ → ℚ)
    (a m b : ℕ) (h1 : a ≤ m) (h2 : m ≤ b)
    (c d : ℚ)
    (hc : (∑ k ∈ Finset.Ico a m, f k) ≤ c)
    (hd : (∑ k ∈ Finset.Ico m b, f k) ≤ d) :
    (∑ k ∈ Finset.Ico a b, f k) ≤ c + d := by
  have h := sum_Ico_split f a m b h1 h2
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackInterval
