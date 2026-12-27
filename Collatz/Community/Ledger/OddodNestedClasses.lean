import Collatz.Community.Ledger.OddodDeeperSpacing

/-! Companion (lean-e):
nesting/counts of the single-creation classes in one 6561-block:
deeper (5536 mod 6561) subset deep (1162 mod 2187) subset hit
(433 mod 729), with 1 / 3 / 9 representatives below 6561 in
progression form. Below/Path NOT established by this alone. -/

namespace CollatzConjecture.OddodNestedClasses

open CollatzConjecture.OddodPattern

/-- Deeper implies hit. -/
theorem deeper_subset_hit {B : ℕ} (h : B % 6561 = 5536) :
    B % 729 = 433 := by
  omega

/-- Hits below `6561` are exactly `433 + 729 * t`, `t < 9`. -/
theorem hit_below_6561_iff {B : ℕ} :
    (B < 6561 ∧ B % 729 = 433) ↔ ∃ t, t < 9 ∧ B = 433 + 729 * t := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨B / 729, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    constructor <;> omega

/-- Deep hits below `6561` are exactly `1162 + 2187 * t`, `t < 3`. -/
theorem deep_below_6561_iff {B : ℕ} :
    (B < 6561 ∧ B % 2187 = 1162) ↔ ∃ t, t < 3 ∧ B = 1162 + 2187 * t := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨B / 2187, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    constructor <;> omega

/-- Deeper hits below `6561` are exactly `5536`. -/
theorem deeper_below_6561_iff {B : ℕ} :
    (B < 6561 ∧ B % 6561 = 5536) ↔ B = 5536 := by
  constructor
  · rintro ⟨h1, h2⟩
    omega
  · intro h
    subst h
    constructor <;> omega

end CollatzConjecture.OddodNestedClasses
