import Collatz.Community.Ledger.OddodHitGap

/-! Companion (lean-e):
deep (r = 7) form of the single-creation criterion: the subclass
B = 1162 mod 2187 of the hit class B = 433 mod 729 is exactly
B = 1 mod 9 with 3^7 | 32B - 5, and gives 7 O steps below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodDeepResidue

open CollatzConjecture.OddodPattern CollatzConjecture.OddodBelowComposition

/-- Deep criterion is the single class `1162 mod 2187`. -/
theorem deep_iff_residue {B : ℕ} :
    (B % 9 = 1 ∧ 3 ^ 7 ∣ 32 * B - 5) ↔ B % 2187 = 1162 := by
  constructor
  · rintro ⟨h9, hdvd⟩
    obtain ⟨q, hq⟩ := hdvd
    omega
  · intro h
    constructor <;> omega

/-- Deep hits are hits: subclass of `433 mod 729`. -/
theorem deep_subset_hit {B : ℕ} (h : B % 2187 = 1162) : B % 729 = 433 := by
  omega

/-- Deep hits give `7` O steps below `4B - 1`. -/
theorem deep_below_seven {B : ℕ} (h : B % 2187 = 1162) :
    oIter 7 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) <
      4 * B - 1 := by
  obtain ⟨h9, hdvd⟩ := deep_iff_residue.mpr h
  exact (oddod_then_oIter_below (by norm_num) (by omega) h9 hdvd).2.2

/-- Deep hits are exactly `1162 + 2187 * t`. -/
theorem deep_iff_exists (B : ℕ) :
    B % 2187 = 1162 ↔ ∃ t, B = 1162 + 2187 * t := by
  constructor
  · intro h
    exact ⟨B / 2187, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

end CollatzConjecture.OddodDeepResidue
