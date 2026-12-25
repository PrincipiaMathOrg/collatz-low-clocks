import Mathlib

/- Finite-core slack max/min budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackFilterGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   pointwise maxima and minima of finite block families.
   Abstract rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackMaxGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- A total is at most the total of pointwise maxima, left. -/
theorem sum_le_sum_max_left :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, max (a i) (b i) :=
  Finset.sum_le_sum fun i _ => le_max_left _ _

/-- A total is at most the total of pointwise maxima, right. -/
theorem sum_le_sum_max_right :
    ∑ i ∈ s, b i ≤ ∑ i ∈ s, max (a i) (b i) :=
  Finset.sum_le_sum fun i _ => le_max_right _ _

/-- Total of pointwise minima is at most the left total. -/
theorem sum_min_le_left :
    ∑ i ∈ s, min (a i) (b i) ≤ ∑ i ∈ s, a i :=
  Finset.sum_le_sum fun i _ => min_le_left _ _

/-- Total of pointwise minima is at most the right total. -/
theorem sum_min_le_right :
    ∑ i ∈ s, min (a i) (b i) ≤ ∑ i ∈ s, b i :=
  Finset.sum_le_sum fun i _ => min_le_right _ _

/-- Pointwise maxima under a common pointwise budget stay
    under its total. -/
theorem sum_max_le_budget
    (ha : ∀ i ∈ s, a i ≤ x i) (hb : ∀ i ∈ s, b i ≤ x i) :
    ∑ i ∈ s, max (a i) (b i) ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum fun i hi => max_le (ha i hi) (hb i hi)

/-- A pointwise floor under both families is under each total
    through the minima total. -/
theorem sum_le_sum_min_budget
    (ha : ∀ i ∈ s, x i ≤ a i) (hb : ∀ i ∈ s, x i ≤ b i) :
    ∑ i ∈ s, x i ≤ ∑ i ∈ s, min (a i) (b i) :=
  Finset.sum_le_sum fun i hi => le_min (ha i hi) (hb i hi)

/-- Max of the two totals is at most the total of pointwise
    maxima. -/
theorem max_sum_le_sum_max :
    max (∑ i ∈ s, a i) (∑ i ∈ s, b i)
      ≤ ∑ i ∈ s, max (a i) (b i) :=
  max_le sum_le_sum_max_left sum_le_sum_max_right

/-- Total of pointwise minima is at most the min of the two
    totals. -/
theorem sum_min_le_min_sum :
    ∑ i ∈ s, min (a i) (b i)
      ≤ min (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  le_min sum_min_le_left sum_min_le_right

end Collatz.Community.Ledger.FiniteCoreSlackMaxGeneric
