import Collatz.Community.Ledger.OddodDeepSpacing

/-! Companion (lean-e):
density/uniqueness form of the deep subclass B = 1162 mod 2187:
exactly one deep hit in every block of 2187 consecutive B, and
deep hits below 2187 * k are exactly 1162 + 2187 * t for t < k.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodDeepDensity

open CollatzConjecture.OddodPattern CollatzConjecture.OddodDeepResidue
  CollatzConjecture.OddodDeepSpacing

/-- Deep hit in a block is unique. -/
theorem deep_unique_in_block {a B C : ℕ} (hB : a ≤ B) (hB2 : B < a + 2187)
    (hC : a ≤ C) (hC2 : C < a + 2187) (h1 : B % 2187 = 1162)
    (h2 : C % 2187 = 1162) : B = C := by
  omega

/-- Deep hits below `2187 * k` are exactly `1162 + 2187 * t`, `t < k`
(for `k ≥ 1` in the forward direction via the bound). -/
theorem deep_below_iff {B k : ℕ} (hk : 1 ≤ k) :
    (B < 2187 * k ∧ B % 2187 = 1162) ↔
      ∃ t, t < k ∧ B = 1162 + 2187 * t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨B / 2187, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    constructor <;> omega

/-- The `k` progression deep hits are distinct and below `2187 * k`
when `k ≥ 1` and index `< k`. -/
theorem progression_deep_below {t k : ℕ} (ht : t < k) :
    1162 + 2187 * t < 2187 * k ∧ (1162 + 2187 * t) % 2187 = 1162 := by
  constructor <;> omega

/-- Progression deep hits are injective. -/
theorem progression_injective {s t : ℕ}
    (h : 1162 + 2187 * s = 1162 + 2187 * t) : s = t := by
  omega

end CollatzConjecture.OddodDeepDensity
