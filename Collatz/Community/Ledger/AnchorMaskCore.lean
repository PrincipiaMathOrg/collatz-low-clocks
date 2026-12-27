import Mathlib

/- Anchor family cover unmarked owner complement: mask slice.
Fifth staged slice of lean-5c6af686802e, deepening AnchorCoverCore,
AnchorDescentCore, AnchorBudgetCore and AnchorOwnerCore. Concrete
signed centres, remaining z masks, exact clocks/stock, literal marked
price and the actual owner assignment are NOT established here. This
file proves abstract mask accounting: masks covered by two owners
split by inclusion-exclusion; a mask class inside the unmarked
complement has cardinality at most the complement; descent iterates
reach a fixed point only at zero; two-contact stock product bound
with asymmetric bounds. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.AnchorMaskCore

/-- Mask classes of two owners: union plus overlap equals the sum. -/
theorem mask_union_add_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
  Finset.card_union_add_card_inter A B

/-- A mask class inside the unmarked complement is at most the
complement in cardinality. -/
theorem mask_le_complement {α : Type*} [DecidableEq α]
    {amb marked masks : Finset α} (h : masks ⊆ amb \ marked) :
    masks.card ≤ (amb \ marked).card :=
  Finset.card_le_card h

/-- Strict descent has no positive fixed point. -/
theorem descent_no_positive_fixed {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) {x : ℕ} (hx : f x = x) :
    x = 0 := by
  by_contra hne
  have hpos : 0 < x := Nat.pos_of_ne_zero hne
  have hlt := h x hpos
  omega

/-- Asymmetric two-contact budget: clock at most 2^60 and stock at
most 2^70 give product at most 2^130. -/
theorem contact_budget_asym {c s : ℕ}
    (hc : c ≤ 2 ^ 60) (hs : s ≤ 2 ^ 70) :
    c * s ≤ 2 ^ 130 := by
  have h1 : c * s ≤ 2 ^ 60 * 2 ^ 70 := Nat.mul_le_mul hc hs
  have h2 : (2 : ℕ) ^ 130 = 2 ^ 60 * 2 ^ 70 := by ring
  omega

/-- Marked masks plus unmarked masks: if marked is at least half the
total then unmarked is at most marked. -/
theorem unmarked_le_marked_of_half {marked unmarked total : ℕ}
    (h : marked + unmarked = total) (hhalf : total ≤ 2 * marked) :
    unmarked ≤ marked := by omega

end CollatzConjecture.AnchorMaskCore
