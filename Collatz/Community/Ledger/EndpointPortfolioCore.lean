import Collatz.Community.Ledger.CantorFeeZeroCore

-- Two distinct endpoint portfolio transfer (abstract core).
-- Ordered (1,2) seed, odd-count matching, distinct-row
-- selection, buyer outside a finite guard, transfer interface.
-- Native-price examples, canonical tariff, exact address and
-- current-rank integration are explicit caller hypotheses,
-- NOT claimed. Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.EndpointPortfolioCore

/-- The ordered seed (1,2) has distinct, ordered endpoints. -/
theorem ordered_seed : (1 : ℕ) < 2 ∧ (1 : ℕ) ≠ 2 := by norm_num

/-- Matching lower-minus-upper odd counts: equal differences
give zero mismatch. -/
theorem odd_count_matching {lower1 upper1 lower2 upper2 : ℤ}
    (h : lower1 - upper1 = lower2 - upper2) :
    (lower1 - upper1) - (lower2 - upper2) = 0 := by linarith

/-- Distinct-row selection: a row distinct from the two named
rays and from k24 is not in the audited set. -/
theorem distinct_row {row ray1 ray2 k24 : ℕ}
    (h1 : row ≠ ray1) (h2 : row ≠ ray2) (h3 : row ≠ k24) :
    row ∉ ({ray1, ray2, k24} : Finset ℕ) := by
  simp [h1, h2, h3]

/-- A buyer outside a named finite guard exists in any infinite
buyer set. -/
theorem buyer_outside_guard {α : Type*} [Infinite α]
    (guard : Finset α) : ∃ b, b ∉ guard := by
  exact Infinite.exists_notMem_finset guard

/-- Transfer interface: a matching donor on a distinct row
removes the buyer obligation, caller identification explicit. -/
theorem transfer_removes {Matching DistinctRow ObligationRemoved : Prop}
    (h : Matching → DistinctRow → ObligationRemoved)
    (hm : Matching) (hd : DistinctRow) : ObligationRemoved :=
  h hm hd

/-- Two distinct endpoints: swapping the portfolio endpoints
gives a different ordered pair. -/
theorem endpoints_distinct {a b : ℕ} (h : a ≠ b) :
    (a, b) ≠ (b, a) := by
  intro hp
  exact h (Prod.mk.injEq .. |>.mp hp).1

end CollatzConjecture.EndpointPortfolioCore
