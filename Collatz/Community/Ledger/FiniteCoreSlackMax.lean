import Mathlib

/- Finite-core slack extremal bounds (lean-f prep, do-not-submit
   until FiniteCoreSlackTwoThreshold lands). Consumer: Ellison
   finite core / slack finite checks and lean-0906d98fb6c4:
   extremal index in a finite window bounds the window total
   and average. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackMax

open Finset

/-- A nonempty finite window has a maximising index. -/
theorem exists_max (f : ℕ → ℚ) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ k ∈ s, ∀ j ∈ s, f j ≤ f k :=
  Finset.exists_max_image s f hs

/-- A nonempty finite window has a minimising index. -/
theorem exists_min (f : ℕ → ℚ) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ k ∈ s, ∀ j ∈ s, f k ≤ f j :=
  Finset.exists_min_image s f hs

/-- Window total is at most size times any uniform upper bound
    attained at an index of the window. -/
theorem sum_le_card_mul_of_forall_le (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : ∀ j ∈ s, f j ≤ f k) :
    (∑ j ∈ s, f j) ≤ s.card * f k := by
  calc (∑ j ∈ s, f j) ≤ ∑ _j ∈ s, f k :=
        Finset.sum_le_sum (fun j hj => hk j hj)
    _ = s.card * f k := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Size times any uniform lower bound attained at an index is
    at most the window total. -/
theorem card_mul_le_sum_of_forall_ge (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : ∀ j ∈ s, f k ≤ f j) :
    s.card * f k ≤ ∑ j ∈ s, f j := by
  calc s.card * f k = ∑ _j ∈ s, f k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, f j :=
        Finset.sum_le_sum (fun j hj => hk j hj)

/-- Some index is at least the window average, in multiplied
    form: total ≤ size * f k. -/
theorem exists_total_le_card_mul (f : ℕ → ℚ) (s : Finset ℕ)
    (hs : s.Nonempty) :
    ∃ k ∈ s, (∑ j ∈ s, f j) ≤ s.card * f k := by
  obtain ⟨k, hk, hmax⟩ := exists_max f s hs
  exact ⟨k, hk, sum_le_card_mul_of_forall_le f s k hmax⟩

/-- Some index is at most the window average, in multiplied
    form: size * f k ≤ total. -/
theorem exists_card_mul_le_total (f : ℕ → ℚ) (s : Finset ℕ)
    (hs : s.Nonempty) :
    ∃ k ∈ s, s.card * f k ≤ ∑ j ∈ s, f j := by
  obtain ⟨k, hk, hmin⟩ := exists_min f s hs
  exact ⟨k, hk, card_mul_le_sum_of_forall_ge f s k hmin⟩

/-- For nonnegative slack each term is at most the window total. -/
theorem term_le_sum_of_nonneg (f : ℕ → ℚ) (s : Finset ℕ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (k : ℕ) (hk : k ∈ s) :
    f k ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum hf hk

end Collatz.Community.Ledger.FiniteCoreSlackMax
