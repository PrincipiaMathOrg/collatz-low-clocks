import Collatz.Community.Ledger.OddodDeepDensity

/-! Companion (lean-e):
deeper (r = 8) form of the single-creation criterion: the subclass
B = 5536 mod 6561 of the deep class B = 1162 mod 2187 is exactly
B = 1 mod 9 with 3^8 | 32B - 5, and gives 8 O steps below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodDeeperResidue

open CollatzConjecture.OddodPattern CollatzConjecture.OddodBelowComposition
  CollatzConjecture.OddodDeepResidue

/-- Deeper criterion is the single class `5536 mod 6561`. -/
theorem deeper_iff_residue {B : ℕ} :
    (B % 9 = 1 ∧ 3 ^ 8 ∣ 32 * B - 5) ↔ B % 6561 = 5536 := by
  constructor
  · rintro ⟨h9, hdvd⟩
    obtain ⟨q, hq⟩ := hdvd
    omega
  · intro h
    constructor <;> omega

/-- Deeper hits are deep hits: subclass of `1162 mod 2187`. -/
theorem deeper_subset_deep {B : ℕ} (h : B % 6561 = 5536) :
    B % 2187 = 1162 := by
  omega

/-- Deeper hits give `8` O steps below `4B - 1`. -/
theorem deeper_below_eight {B : ℕ} (h : B % 6561 = 5536) :
    oIter 8 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) <
      4 * B - 1 := by
  obtain ⟨h9, hdvd⟩ := deeper_iff_residue.mpr h
  exact (oddod_then_oIter_below (by norm_num) (by omega) h9 hdvd).2.2

/-- Deeper hits are exactly `5536 + 6561 * t`. -/
theorem deeper_iff_exists (B : ℕ) :
    B % 6561 = 5536 ↔ ∃ t, B = 5536 + 6561 * t := by
  constructor
  · intro h
    exact ⟨B / 6561, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

end CollatzConjecture.OddodDeeperResidue
