import Mathlib

/- Finite-core slack generic budgets (lean-f prep,
   do-not-submit while FiniteCoreSlackUndecet check in flight).
   Consumer: Ellison finite core / slack finite checks:
   arbitrary finite block families combine, excess splits,
   and slack transfers, subsuming the fixed-N budget files.
   Abstract rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackGeneric

open Finset

variable {ι : Type*} {s t : Finset ι} {a b : ι → ℚ}

/-- Block totals under their budgets combine over any finset. -/
theorem sum_le_sum_budget (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i :=
  Finset.sum_le_sum h

/-- Excess splits additively over any finset. -/
theorem excess_sum :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i :=
  Finset.sum_sub_distrib a b

/-- Slack transfers between two block families. -/
theorem transfer_le (dlt : ℚ)
    (ha : ∑ i ∈ s, a i ≤ (∑ i ∈ s, b i) - dlt)
    (hb : ∑ i ∈ t, a i ≤ (∑ i ∈ t, b i) + dlt) :
    (∑ i ∈ s, a i) + ∑ i ∈ t, a i
      ≤ (∑ i ∈ s, b i) + ∑ i ∈ t, b i := by linarith

/-- Budget iff first family fits the remainder. -/
theorem le_iff (x : ℚ) :
    (∑ i ∈ s, a i) + ∑ i ∈ t, a i ≤ x
      ↔ ∑ i ∈ s, a i ≤ x - ∑ i ∈ t, a i := by
  constructor <;> intro hh <;> linarith

/-- A nonnegative family's single block is bounded by its total budget. -/
theorem single_le_of_sum_le {i : ι} (hi : i ∈ s)
    (h0 : ∀ j ∈ s, 0 ≤ a j) (x : ℚ) (hsum : ∑ j ∈ s, a j ≤ x) :
    a i ≤ x := by
  have h1 : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum h0 hi
  linarith

/-- Uniform per-block cap bounds the total by cardinality times cap. -/
theorem sum_le_card_mul (c : ℚ) (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, a i ≤ s.card • c := by
  calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card • c := Finset.sum_const c

/-- Uniform per-block floor bounds the total below. -/
theorem card_mul_le_sum (c : ℚ) (h : ∀ i ∈ s, c ≤ a i) :
    s.card • c ≤ ∑ i ∈ s, a i := by
  calc s.card • c = ∑ _i ∈ s, c := (Finset.sum_const c).symm
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum h

/-- Zero total. -/
theorem zero_total : ∑ _i ∈ s, (0 : ℚ) = 0 :=
  Finset.sum_const_zero

end Collatz.Community.Ledger.FiniteCoreSlackGeneric
