import Collatz.Community.Ledger.OddodDeeperResidue

/-! Companion (lean-e):
spacing/block form of the deeper (r = 8) subclass B = 5536 mod 6561:
distinct deeper hits at least 6561 apart, every block of 6561
consecutive B contains a deeper hit giving 8 O steps below 4B - 1,
and that hit is unique in the block.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodDeeperSpacing

open CollatzConjecture.OddodPattern CollatzConjecture.OddodDeeperResidue

/-- Distinct deeper hits are at least `6561` apart. -/
theorem deeper_spacing {B C : ℕ} (hB : B % 6561 = 5536)
    (hC : C % 6561 = 5536) (h : B < C) : B + 6561 ≤ C := by
  omega

/-- Every block `[a, a + 6561)` contains a deeper hit. -/
theorem exists_deeper_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 6561 ∧ B % 6561 = 5536 := by
  refine ⟨a + (5536 + 6561 - a % 6561) % 6561, by omega, by omega, ?_⟩
  omega

/-- Every block `[a, a + 6561)` contains a B with 8 O below `4B - 1`. -/
theorem exists_deeper_below_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 6561 ∧
      oIter 8 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) <
        4 * B - 1 := by
  obtain ⟨B, h1, h2, h3⟩ := exists_deeper_in_block a
  exact ⟨B, h1, h2, deeper_below_eight h3⟩

/-- Deeper hit in a block is unique. -/
theorem deeper_unique_in_block {a B C : ℕ} (hB : a ≤ B)
    (hB2 : B < a + 6561) (hC : a ≤ C) (hC2 : C < a + 6561)
    (h1 : B % 6561 = 5536) (h2 : C % 6561 = 5536) : B = C := by
  omega

end CollatzConjecture.OddodDeeperSpacing
