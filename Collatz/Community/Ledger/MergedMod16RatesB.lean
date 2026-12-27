import Collatz.Community.Ledger.MergedMod16Rates

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/- Merged counts by h mod 16 (even classes), h < 20000, part B.

Classes `s = 4, 5, 6, 7` (residues `h % 16 = 8, 10, 12, 14`) with the
same entry conditions and Merged bridge as part A, plus the assembled
total over all eight even classes and the census rate range
0.560–0.634 in exact integer form (`700 ≤ count ≤ 792` out of 1250;
700/1250 = 0.560 exactly and 792/1250 = 0.6336 ≤ 0.634). -/
namespace CollatzConjecture.MergedMod16Rates

open CollatzConjecture.MergedEvenScan CollatzConjecture.OriginalPaidRayResidual

/-- Entry condition on class `s = 4`. -/
theorem entry_4 : ∀ j < 1250, mergedB (8 * j + 4) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 4)) (9 * (82 + 576 * (8 * j + 4)) - 1) = true := by
  decide

/-- Entry condition on class `s = 5`. -/
theorem entry_5 : ∀ j < 1250, mergedB (8 * j + 5) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 5)) (9 * (82 + 576 * (8 * j + 5)) - 1) = true := by
  decide

/-- Entry condition on class `s = 6`. -/
theorem entry_6 : ∀ j < 1250, mergedB (8 * j + 6) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 6)) (9 * (82 + 576 * (8 * j + 6)) - 1) = true := by
  decide

/-- Entry condition on class `s = 7`. -/
theorem entry_7 : ∀ j < 1250, mergedB (8 * j + 7) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 7)) (9 * (82 + 576 * (8 * j + 7)) - 1) = true := by
  decide

/-- Scanned Merged count in class `h % 16 = 8` below 20000: 778 of 1250. -/
theorem classCount_4 : classCount 4 = 778 := by decide

/-- Scanned Merged count in class `h % 16 = 10` below 20000: 700 of 1250. -/
theorem classCount_5 : classCount 5 = 700 := by decide

/-- Scanned Merged count in class `h % 16 = 12` below 20000: 743 of 1250. -/
theorem classCount_6 : classCount 6 = 743 := by decide

/-- Scanned Merged count in class `h % 16 = 14` below 20000: 745 of 1250. -/
theorem classCount_7 : classCount 7 = 745 := by decide

/-- On class `h % 16 = 8` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_4 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 4)) ↔ mergedB (8 * j + 4) = true :=
  merged_iff_mergedB_of_entry (entry_4 j hj)

/-- On class `h % 16 = 10` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_5 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 5)) ↔ mergedB (8 * j + 5) = true :=
  merged_iff_mergedB_of_entry (entry_5 j hj)

/-- On class `h % 16 = 12` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_6 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 6)) ↔ mergedB (8 * j + 6) = true :=
  merged_iff_mergedB_of_entry (entry_6 j hj)

/-- On class `h % 16 = 14` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_7 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 7)) ↔ mergedB (8 * j + 7) = true :=
  merged_iff_mergedB_of_entry (entry_7 j hj)

/-- Total over the eight even classes: exactly 5976 of the 10000 even
heights `h < 20000` satisfy `Merged (82 + 288 * h)`, matching the
landed full-range scan count. -/
theorem total_merged_even :
    classCount 0 + classCount 1 + classCount 2 + classCount 3 +
    classCount 4 + classCount 5 + classCount 6 + classCount 7 = 5976 := by
  rw [classCount_0, classCount_1, classCount_2, classCount_3,
    classCount_4, classCount_5, classCount_6, classCount_7]

/-- Census rate range, exact integer form: every even class rate lies
between 0.560 and 0.634 (`700 = 0.560 * 1250 ≤ count ≤ 792 ≤ 0.634 *
1250 = 792.5`). -/
theorem rates_in_census_range :
    (700 ≤ classCount 0 ∧ classCount 0 ≤ 792) ∧
    (700 ≤ classCount 1 ∧ classCount 1 ≤ 792) ∧
    (700 ≤ classCount 2 ∧ classCount 2 ≤ 792) ∧
    (700 ≤ classCount 3 ∧ classCount 3 ≤ 792) ∧
    (700 ≤ classCount 4 ∧ classCount 4 ≤ 792) ∧
    (700 ≤ classCount 5 ∧ classCount 5 ≤ 792) ∧
    (700 ≤ classCount 6 ∧ classCount 6 ≤ 792) ∧
    (700 ≤ classCount 7 ∧ classCount 7 ≤ 792) := by
  rw [classCount_0, classCount_1, classCount_2, classCount_3,
    classCount_4, classCount_5, classCount_6, classCount_7]
  omega

end CollatzConjecture.MergedMod16Rates
