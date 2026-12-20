import Collatz.Community.Ledger.OddodDeepResidue

/-! Companion (lean-e):
spacing/block form of the deep (r = 7) single-creation subclass
B = 1162 mod 2187: distinct deep hits are at least 2187 apart,
every block of 2187 consecutive B contains exactly one deep hit,
and that hit gives 7 O steps below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodDeepSpacing

open CollatzConjecture.OddodPattern CollatzConjecture.OddodDeepResidue

/-- Distinct deep hits are at least `2187` apart. -/
theorem deep_spacing {B C : ℕ} (hB : B % 2187 = 1162)
    (hC : C % 2187 = 1162) (h : B < C) : B + 2187 ≤ C := by
  omega

/-- Every block `[a, a + 2187)` contains a deep hit. -/
theorem exists_deep_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 2187 ∧ B % 2187 = 1162 := by
  refine ⟨a + (1162 + 2187 - a % 2187) % 2187, by omega, by omega, ?_⟩
  omega

/-- Every block `[a, a + 2187)` contains a B with 7 O below `4B - 1`. -/
theorem exists_deep_below_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 2187 ∧
      oIter 7 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) <
        4 * B - 1 := by
  obtain ⟨B, h1, h2, h3⟩ := exists_deep_in_block a
  exact ⟨B, h1, h2, deep_below_seven h3⟩

/-- No deep hit strictly between consecutive progression deep hits. -/
theorem no_deep_between {B t : ℕ} (h1 : 1162 + 2187 * t < B)
    (h2 : B < 1162 + 2187 * (t + 1)) : B % 2187 ≠ 1162 := by
  omega

end CollatzConjecture.OddodDeepSpacing
