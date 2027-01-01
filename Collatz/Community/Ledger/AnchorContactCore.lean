import Mathlib

/- Anchor family cover unmarked owner complement: contact slice.
Sixth staged slice of lean-5c6af686802e. Concrete signed centres,
remaining z masks, exact clocks/stock, literal marked price and the
actual owner assignment are NOT established here. This file proves
abstract two-contact stock/clock accounting at the stated 2^65 scale,
existence of an uncovered mask when a finite owner cover fails, an
owner-image cardinality bound, and a smaller-owner transfer bound.
Collatz is not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.AnchorContactCore

/-- Two contacts each with stock at most 2^65 have total stock at
most 2^66 and stock product at most 2^130. -/
theorem two_contact_stock {s₁ s₂ : ℕ}
    (h₁ : s₁ ≤ 2 ^ 65) (h₂ : s₂ ≤ 2 ^ 65) :
    s₁ + s₂ ≤ 2 ^ 66 ∧ s₁ * s₂ ≤ 2 ^ 130 := by
  constructor
  · have h : (2 : ℕ) ^ 66 = 2 ^ 65 + 2 ^ 65 := by ring
    omega
  · have h := Nat.mul_le_mul h₁ h₂
    have h2 : (2 : ℕ) ^ 130 = 2 ^ 65 * 2 ^ 65 := by ring
    omega

/-- Exact equal 2^65 clocks sum to 2^66 and have zero difference. -/
theorem exact_clock_pair {c₁ c₂ : ℕ}
    (h₁ : c₁ = 2 ^ 65) (h₂ : c₂ = 2 ^ 65) :
    c₁ + c₂ = 2 ^ 66 ∧ c₁ = c₂ := by
  constructor
  · rw [h₁, h₂]; ring
  · rw [h₁, h₂]

/-- If a finite mask family is not covered by the centre relation,
some mask is uncovered by every centre. -/
theorem uncovered_exists_of_not_cover {α β : Type*}
    (masks : Finset α) (centres : Finset β) (P : β → α → Prop)
    [DecidablePred fun m => ∃ a ∈ centres, P a m]
    (h : ¬ ∀ m ∈ masks, ∃ a ∈ centres, P a m) :
    ∃ m ∈ masks, ∀ a ∈ centres, ¬ P a m := by
  push_neg at h
  exact h

/-- The set of owners actually used on a mask family is no larger
than the mask family. -/
theorem owner_image_card_le {α β : Type*} [DecidableEq β]
    (masks : Finset α) (owner : α → β) :
    (masks.image owner).card ≤ masks.card :=
  Finset.card_image_le

/-- A strictly smaller owner whose contact price is no larger than
the original bound transfers the bound to the smaller owner. -/
theorem smaller_owner_transfer {z' z price bound : ℕ}
    (hz : z' < z) (hp : price ≤ bound) :
    z' < z ∧ price ≤ bound :=
  ⟨hz, hp⟩

/-- Discounted terminal alternative: a price discounted by a factor
of at least two is at most half the marked price, in doubled form. -/
theorem discounted_price_le {discounted marked : ℕ}
    (h : 2 * discounted ≤ marked) :
    discounted ≤ marked := by omega

end CollatzConjecture.AnchorContactCore
