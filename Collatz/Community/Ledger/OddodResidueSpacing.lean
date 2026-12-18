import Collatz.Community.Ledger.OddodResidueClass

/-! Companion (lean-e):
spacing/density form of the single-creation criterion class
B = 433 mod 729: hits are exactly 729 apart at closest, and every
block of 729 consecutive B contains a hit, which then satisfies
ODDOD then 6 O steps below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodResidueSpacing

open CollatzConjecture.OddodPattern CollatzConjecture.OddodResidueClass

/-- Distinct hits are at least `729` apart. -/
theorem residue_spacing {B₁ B₂ : ℕ} (h₁ : B₁ % 729 = 433)
    (h₂ : B₂ % 729 = 433) (h : B₁ < B₂) : B₁ + 729 ≤ B₂ := by
  omega

/-- Every block of `729` consecutive values contains a hit. -/
theorem exists_residue_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 729 ∧ B % 729 = 433 := by
  refine ⟨a + (433 + 729 - a % 729) % 729, by omega, by omega, by omega⟩

/-- Consumer form: every block contains a `B` with the below bound. -/
theorem exists_below_in_block (a : ℕ) :
    ∃ B, a ≤ B ∧ B < a + 729 ∧
      oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) < 4 * B - 1 := by
  obtain ⟨B, ha, hb, hres⟩ := exists_residue_in_block a
  exact ⟨B, ha, hb, residue_below hres⟩

end CollatzConjecture.OddodResidueSpacing
