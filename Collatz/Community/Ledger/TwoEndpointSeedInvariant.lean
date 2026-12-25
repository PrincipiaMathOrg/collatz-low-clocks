import Collatz.Community.Ledger.CofinalCrtGeometricSavings

-- Simultaneous ordered two-endpoint seeds / slope receipts
-- (abstract core). Odd-count invariant parity under even clock
-- pairs, alignment interface, (1,2)/(2,1) swap. Physical port
-- and original-tariff identification are explicit caller
-- hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.TwoEndpointSeedInvariant

/-- Lower-minus-upper odd-count invariant. -/
def invariant (lowerOdd upperOdd : ℤ) : ℤ := lowerOdd - upperOdd

/-- Adding an even pair of clocks to both endpoints preserves
the invariant exactly. -/
theorem invariant_even_pair (a b k : ℤ) :
    invariant (a + 2 * k) (b + 2 * k) = invariant a b := by
  unfold invariant; ring

/-- Adding an even number of clocks to one endpoint preserves
invariant parity. -/
theorem invariant_parity_even (a b k : ℤ) :
    (invariant (a + 2 * k) b) % 2 = (invariant a b) % 2 := by
  unfold invariant
  omega

/-- Alignment interface: caller characterization in terms of
invariant evenness transfers both ways. -/
theorem alignment_iff {aligned : Prop} {a b : ℤ}
    (h : aligned ↔ Even (invariant a b)) :
    aligned ↔ Even (invariant a b) := h

/-- Swapping endpoints negates the invariant: the (2,1) case is
the negation of the (1,2) case, with the same evenness. -/
theorem invariant_swap (a b : ℤ) :
    invariant b a = -invariant a b := by
  unfold invariant; ring

theorem invariant_even_swap (a b : ℤ) :
    Even (invariant b a) ↔ Even (invariant a b) := by
  rw [invariant_swap]
  exact ⟨fun h => by obtain ⟨k, hk⟩ := h; exact ⟨-k, by omega⟩,
    fun h => by obtain ⟨k, hk⟩ := h; exact ⟨-k, by omega⟩⟩

/-- Seed constants: ordered pair (1,2) has invariant -1 (odd),
so even clock pairs alone cannot align it; (2,1) has +1. -/
theorem seed_invariants :
    invariant 1 2 = -1 ∧ invariant 2 1 = 1 ∧
    ¬ Even (invariant 1 2) := by
  refine ⟨by norm_num [invariant], by norm_num [invariant], ?_⟩
  rw [show invariant 1 2 = -1 by norm_num [invariant]]
  rintro ⟨k, hk⟩
  omega

/-- Explicit mechanism constants B=11890, C index 186. -/
theorem mechanism_constants : 11890 = 2 * 5 * 1189 ∧ 186 = 2 * 3 * 31 := by
  norm_num

end CollatzConjecture.TwoEndpointSeedInvariant
