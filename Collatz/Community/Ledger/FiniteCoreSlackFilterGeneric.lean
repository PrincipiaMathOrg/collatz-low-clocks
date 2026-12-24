import Mathlib

/- Finite-core slack filter budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackProductGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   subfamilies cut out by a predicate on finite block
   families. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackFilterGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a : ι → ℚ}
  {p q : ι → Prop} [DecidablePred p] [DecidablePred q]

/-- A finite total splits over a predicate and its negation. -/
theorem sum_filter_split :
    (∑ i ∈ s.filter p, a i) + ∑ i ∈ s.filter (fun i => ¬ p i), a i
      = ∑ i ∈ s, a i :=
  Finset.sum_filter_add_sum_filter_not s p a

/-- With nonnegative complementary blocks, the filtered total
    is at most the whole total. -/
theorem sum_filter_le_total
    (h : ∀ i ∈ s.filter (fun i => ¬ p i), 0 ≤ a i) :
    ∑ i ∈ s.filter p, a i ≤ ∑ i ∈ s, a i := by
  have hsplit := sum_filter_split (s := s) (a := a) (p := p)
  have hnn : 0 ≤ ∑ i ∈ s.filter (fun i => ¬ p i), a i :=
    Finset.sum_nonneg h
  linarith

/-- Filtered total inherits a whole-total budget when the
    complementary blocks are nonnegative. -/
theorem sum_filter_le_budget {x : ℚ}
    (h : ∀ i ∈ s.filter (fun i => ¬ p i), 0 ≤ a i)
    (hx : ∑ i ∈ s, a i ≤ x) :
    ∑ i ∈ s.filter p, a i ≤ x :=
  le_trans (sum_filter_le_total h) hx

/-- Weakening the predicate can only grow a nonnegative
    filtered total. -/
theorem sum_filter_mono (h : ∀ i ∈ s, p i → q i)
    (hnn : ∀ i ∈ s.filter q, 0 ≤ a i) :
    ∑ i ∈ s.filter p, a i ≤ ∑ i ∈ s.filter q, a i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, h i hi.1 hi.2⟩
  · intro i hi _
    exact hnn i hi

/-- Filtered total of nonnegative blocks is nonnegative. -/
theorem sum_filter_nonneg (h : ∀ i ∈ s.filter p, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s.filter p, a i :=
  Finset.sum_nonneg h

/-- Filtered total of positive blocks over a nonempty filtered
    family is positive. -/
theorem sum_filter_pos (hs : (s.filter p).Nonempty)
    (h : ∀ i ∈ s.filter p, 0 < a i) :
    0 < ∑ i ∈ s.filter p, a i :=
  Finset.sum_pos h hs

/-- Filtering cannot increase the block count. -/
theorem card_filter_le : (s.filter p).card ≤ s.card :=
  Finset.card_filter_le s p

/-- Constant blocks over a filtered family total count times
    the constant. -/
theorem sum_filter_const (c : ℚ) :
    ∑ _i ∈ s.filter p, c = (s.filter p).card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackFilterGeneric
