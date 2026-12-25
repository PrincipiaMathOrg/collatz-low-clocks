import Mathlib
/-! # e-automaton top-chain equivalence: generic core
Pool-exhaustion claim of critic-parked lean-60061194aa53.
Critic steer: counting/average statement, Q at no single
caller. Only generic threshold/equivalence interfaces.
No e-automaton identification, no Haar identity for the
actual system, neither open step established. -/
namespace CollatzConjecture.EAutomatonTopChainCore

/-- Threshold hit criterion is monotone in the valuation. -/
theorem hit_mono {v w D : ℕ} (h : v ≤ w) (hv : 14 ≤ v + D) :
    14 ≤ w + D := by omega

/-- Reverse-gap bound: gap at most D iff valuation at least
14 - D, in additive form avoiding truncated subtraction. -/
theorem gap_iff {v D : ℕ} : (14 ≤ v + D) ↔ (14 - D ≤ v) := by
  omega

/-- Counting bound interface: a subset count is at most the
ambient count. -/
theorem count_le {α : Type*} (s t : Finset α) (h : s ⊆ t) :
    s.card ≤ t.card := Finset.card_le_card h

/-- Average/count does not give every caller. -/
theorem count_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.EAutomatonTopChainCore
