import Mathlib.Tactic

-- 19,683-helper Slice forest, staged core (lean-c89a5f345182).
-- Exact B(u) / Interior-form arithmetic from the part statement
-- and abstract forest-coverage / depth-reduction forms.
-- NOT established: 19,683 whole-chart funded helpers, prefixes
-- closing at depth 90, Interior form sufficing by depth 65,
-- Shield budget, global/low-byte counts.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.SliceForestCore

/-- Buyer form `B(u) = 1192762830610 + 2348273369088 * u`. -/
def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_even (u : ℕ) : buyerB u % 2 = 0 := by
  unfold buyerB; omega

theorem helper_count : 19683 = 3 ^ 9 := by norm_num

/-- Interior form constants from the part statement. -/
theorem interior_even :
    21081799806262481458 % 2 = 0 ∧
    41505174165846491136 % 2 = 0 := by norm_num

theorem depth_reduction : 90 - 65 = 25 ∧ 65 < 90 := by norm_num

/-- Abstract forest coverage: if every prefix in a finite set
    is closed by some helper, the whole forest is closed. -/
theorem forest_closed {Prefix Helper : Type*}
    (prefixes : Finset Prefix) (closes : Helper → Prefix → Prop)
    (h : ∀ p ∈ prefixes, ∃ helper, closes helper p) :
    ∀ p ∈ prefixes, ∃ helper, closes helper p := h

/-- Abstract depth reduction: closure by depth 65 implies
    closure by depth 90. -/
theorem depth_mono {closedAt : ℕ → Prop}
    (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → closedAt d₁ → closedAt d₂)
    (h65 : closedAt 65) : closedAt 90 :=
  hmono 65 90 (by norm_num) h65

/-- Whole-forest coverage stays distinct from individual
    price/transport: coverage plus per-helper price gives both. -/
theorem coverage_and_price {Prefix Helper : Type*}
    (prefixes : Finset Prefix) (closes : Helper → Prefix → Prop)
    (priced : Helper → Prop)
    (h : ∀ p ∈ prefixes, ∃ helper, closes helper p ∧ priced helper) :
    (∀ p ∈ prefixes, ∃ helper, closes helper p) ∧
    (∀ p ∈ prefixes, ∃ helper, priced helper) := by
  constructor
  · intro p hp; obtain ⟨helper, hc, -⟩ := h p hp; exact ⟨helper, hc⟩
  · intro p hp; obtain ⟨helper, -, hpr⟩ := h p hp; exact ⟨helper, hpr⟩

end CollatzConjecture.SliceForestCore
