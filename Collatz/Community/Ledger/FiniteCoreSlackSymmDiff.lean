import Mathlib

/- Finite-core slack symmetric difference (lean-f prep,
   do-not-submit until FiniteCoreSlackIntersect lands).
   Consumer: Ellison finite core / slack finite checks: the two one-sided differences of
   overlapping finite windows are disjoint, each window
   splits into its difference plus the overlap, and bad
   counts split over the symmetric difference. Abstract
   rational algebra only; no external constant, absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSymmDiff

open Finset

/-- The two one-sided differences are disjoint. -/
theorem disjoint_sdiff_sdiff (s t : Finset ℕ) :
    Disjoint (s \ t) (t \ s) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  exact (Finset.mem_sdiff.mp hk2).2
    (Finset.mem_sdiff.mp hk1).1

/-- A window splits into its difference and the overlap. -/
theorem sdiff_union_inter (s t : Finset ℕ) :
    (s \ t) ∪ (s ∩ t) = s := by
  ext k
  simp only [Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter]
  tauto

/-- The difference and the overlap are disjoint. -/
theorem disjoint_sdiff_inter (s t : Finset ℕ) :
    Disjoint (s \ t) (s ∩ t) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  exact (Finset.mem_sdiff.mp hk1).2
    (Finset.mem_inter.mp hk2).2

/-- Window total is difference total plus overlap total. -/
theorem sum_sdiff_add_sum_inter (f : ℕ → ℚ)
    (s t : Finset ℕ) :
    (∑ k ∈ s \ t, f k) + (∑ k ∈ s ∩ t, f k)
      = ∑ k ∈ s, f k := by
  conv_rhs => rw [← sdiff_union_inter s t]
  rw [Finset.sum_union (disjoint_sdiff_inter s t)]

/-- Window size is difference size plus overlap size. -/
theorem card_sdiff_add_card_inter (s t : Finset ℕ) :
    (s \ t).card + (s ∩ t).card = s.card := by
  conv_rhs => rw [← sdiff_union_inter s t]
  rw [Finset.card_union_of_disjoint
    (disjoint_sdiff_inter s t)]

/-- Symmetric-difference total is the sum of the two
    one-sided difference totals. -/
theorem sum_symmdiff (f : ℕ → ℚ) (s t : Finset ℕ) :
    (∑ k ∈ (s \ t) ∪ (t \ s), f k)
      = (∑ k ∈ s \ t, f k) + ∑ k ∈ t \ s, f k :=
  Finset.sum_union (disjoint_sdiff_sdiff s t)

/-- Symmetric-difference size is the sum of the two
    one-sided difference sizes. -/
theorem card_symmdiff (s t : Finset ℕ) :
    ((s \ t) ∪ (t \ s)).card
      = (s \ t).card + (t \ s).card :=
  Finset.card_union_of_disjoint
    (disjoint_sdiff_sdiff s t)

/-- Bad count over the symmetric difference splits over
    the two one-sided differences. -/
theorem card_bad_symmdiff (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) :
    (((s \ t) ∪ (t \ s)).filter (fun k => u < f k)).card
      = ((s \ t).filter (fun k => u < f k)).card
        + ((t \ s).filter (fun k => u < f k)).card := by
  have h1 : ((s \ t) ∪ (t \ s)).filter
        (fun k => u < f k)
      = (s \ t).filter (fun k => u < f k)
        ∪ (t \ s).filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [h1, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ (s \ t))
    (Finset.filter_subset _ (t \ s))
    (disjoint_sdiff_sdiff s t)

/-- For nonnegative slack the symmetric-difference total
    is at most the sum of the two window totals. -/
theorem sum_symmdiff_le_add_of_nonneg (f : ℕ → ℚ)
    (s t : Finset ℕ) (hs : ∀ k ∈ s, 0 ≤ f k)
    (ht : ∀ k ∈ t, 0 ≤ f k) :
    (∑ k ∈ (s \ t) ∪ (t \ s), f k)
      ≤ (∑ k ∈ s, f k) + ∑ k ∈ t, f k := by
  rw [sum_symmdiff]
  have h1 : (∑ k ∈ s \ t, f k) ≤ ∑ k ∈ s, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun k hk _ => hs k hk)
  have h2 : (∑ k ∈ t \ s, f k) ≤ ∑ k ∈ t, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun k hk _ => ht k hk)
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackSymmDiff
