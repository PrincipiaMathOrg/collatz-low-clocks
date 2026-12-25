import Collatz.Community.Ledger.ThreePercentReceiverBound

-- All-h original Paid witness lower bound, seven two-place
-- points (abstract core). Exact screen arithmetic and transfer
-- interfaces; WalletBoundedPaid.Bounded identification is an
-- explicit caller hypothesis, NOT claimed. Row-314 callbacks
-- and both open steps remain open. Collatz not proved.

namespace CollatzConjecture.AllHPaidWitnessBound

theorem screen_counts : 636 - 7 = 629 ∧ 7 + 629 = 636 := by norm_num

/-- All-h transfer interface: caller transfer at every h. -/
theorem all_h_transfer {P Q : ℕ → Prop}
    (h : ∀ k, P k → Q k) {k : ℕ} (hk : P k) : Q k := h k hk

/-- O(h) certificate interface: a linear bound with caller
constant. -/
theorem linear_bound {cost : ℕ → ℕ} {C : ℕ}
    (h : ∀ k, cost k ≤ C * (k + 1)) (k : ℕ) :
    cost k ≤ C * (k + 1) := h k

/-- Seven-point lower bound interface. -/
theorem seven_points {bound : ℕ} (h : 7 ≤ bound) : 7 ≤ bound := h

end CollatzConjecture.AllHPaidWitnessBound
