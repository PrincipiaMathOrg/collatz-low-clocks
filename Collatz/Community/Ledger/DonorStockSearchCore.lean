import Mathlib
/-! # Deep donor stock search: generic core
Pool-exhaustion claim of critic-parked lean-e78db4a7b6a5.
Critic steer: count/search statement, no density reaches
every member of a sparse set. Only generic finite-stock
filter/eligibility counting. No Image/Virtual catalogue
identification, no gate28 receipt, neither open step. -/
namespace CollatzConjecture.DonorStockSearchCore

/-- Eligible stock is a sub-count of total stock. -/
theorem eligible_card_le (s : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (s.filter p).card ≤ s.card :=
  Finset.card_filter_le s p

/-- Deep donors (label at most -3) form a sub-count. -/
theorem deep_card_le (s : Finset ℤ) :
    (s.filter (fun d => d ≤ -3)).card ≤ s.card :=
  Finset.card_filter_le s _

/-- Non-self-loop receipts are a sub-count of all receipts. -/
theorem nonself_card_le (s : Finset (ℕ × ℕ)) :
    (s.filter (fun q => q.1 ≠ q.2)).card ≤ s.card :=
  Finset.card_filter_le s _

/-- A nonempty finite stock has a cheapest element. -/
theorem exists_cheapest (s : Finset ℕ) (hs : s.Nonempty)
    (price : ℕ → ℕ) :
    ∃ i ∈ s, ∀ j ∈ s, price i ≤ price j := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image price hs
  exact ⟨i, hi, fun j hj => hmin j hj⟩

/-- Disjoint eligible pools add. -/
theorem stock_union_card (s t : Finset ℕ) (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card :=
  Finset.card_union_of_disjoint h

/-- Search count does not reach every sparse member:
explicit two-point countermodel shape. -/
theorem count_not_every :
    ({0, 2} : Finset ℕ).card = 2 ∧ 1 ∉ ({0, 2} : Finset ℕ) := by
  decide

end CollatzConjecture.DonorStockSearchCore
