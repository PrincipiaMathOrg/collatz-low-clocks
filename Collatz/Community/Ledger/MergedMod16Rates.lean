import Collatz.Community.Ledger.MergedEvenScanBase

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/- Merged counts by h mod 16 (even classes), h < 20000, part A.

The landed scan `MergedEvenScanBase` decides `Merged B` at
`B = 82 + 576 * t` (even heights `h = 2 * t`) by the bounded Bool test
`mergedB t = lockDiag 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1)`, with
soundness both ways on entries reaching the diagonal or the anti-phase
pair within 400 steps.  The even height class `h % 16 = 2 * s` is
`t % 8 = s`; below `h < 20000` each of the eight even classes has
exactly 1250 members `t = 8 * j + s`, `j < 1250`.

This file proves, by kernel `decide`, the exact scanned counts for
`s = 0, 1, 2, 3` (residues `h % 16 = 0, 2, 4, 6`) and the bridge
`Merged (82 + 576 * t) ↔ mergedB t = true` on those classes, so the
counts are Merged counts, not merely Bool counts.  Classes
`s = 4, 5, 6, 7`, the total 5976, and the census rate range are in
`MergedMod16RatesB`.  Scope: this finite slice only; both row-314
callbacks and ChartAsk remain open. -/
namespace CollatzConjecture.MergedMod16Rates

open CollatzConjecture.MergedEvenScan CollatzConjecture.OriginalPaidRayResidual

/-- Number of scanned Merged hits in the even height class
`h % 16 = 2 * s` below `h = 20000` (so `t = 8 * j + s`, `j < 1250`). -/
def classCount (s : ℕ) : ℕ :=
  ((List.range 1250).map (fun j => 8 * j + s)).countP mergedB

/-- Entry condition on class `s = 0`: diagonal within 400 steps or the
anti-phase pair (1, 2) / (2, 1) within 400 steps. -/
theorem entry_0 : ∀ j < 1250, mergedB (8 * j + 0) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 0)) (9 * (82 + 576 * (8 * j + 0)) - 1) = true := by
  decide

/-- Entry condition on class `s = 1` (see `entry_0`). -/
theorem entry_1 : ∀ j < 1250, mergedB (8 * j + 1) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 1)) (9 * (82 + 576 * (8 * j + 1)) - 1) = true := by
  decide

/-- Entry condition on class `s = 2` (see `entry_0`). -/
theorem entry_2 : ∀ j < 1250, mergedB (8 * j + 2) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 2)) (9 * (82 + 576 * (8 * j + 2)) - 1) = true := by
  decide

/-- Entry condition on class `s = 3` (see `entry_0`). -/
theorem entry_3 : ∀ j < 1250, mergedB (8 * j + 3) = true ∨
    lockAnti 400 (82 + 576 * (8 * j + 3)) (9 * (82 + 576 * (8 * j + 3)) - 1) = true := by
  decide

/-- Scanned Merged count in class `h % 16 = 0` below 20000: 730 of 1250. -/
theorem classCount_0 : classCount 0 = 730 := by decide

/-- Scanned Merged count in class `h % 16 = 2` below 20000: 792 of 1250. -/
theorem classCount_1 : classCount 1 = 792 := by decide

/-- Scanned Merged count in class `h % 16 = 4` below 20000: 713 of 1250. -/
theorem classCount_2 : classCount 2 = 713 := by decide

/-- Scanned Merged count in class `h % 16 = 6` below 20000: 775 of 1250. -/
theorem classCount_3 : classCount 3 = 775 := by decide

/-- Bridge: on an entry reaching the diagonal or the anti-phase pair
within 400 steps, the bounded Bool test decides the landed `Merged`. -/
theorem merged_iff_mergedB_of_entry {t : ℕ}
    (entry : mergedB t = true ∨
      lockAnti 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1) = true) :
    Merged (82 + 576 * t) ↔ mergedB t = true := by
  constructor
  · intro hM
    rcases entry with h | h
    · exact h
    · obtain ⟨u, -, hu⟩ := lockAnti_spec h
      have hM' : ∃ w, shortcutStep^[w] (82 + 576 * t) =
          shortcutStep^[w] (9 * (82 + 576 * t) - 1) := hM
      exact absurd hM' (not_merged_of_anti hu)
  · intro h
    obtain ⟨w, -, hw⟩ := lockDiag_spec h
    show ∃ w, shortcutStep^[w] (82 + 576 * t) =
      shortcutStep^[w] (9 * (82 + 576 * t) - 1)
    exact ⟨w, hw⟩

/-- On class `h % 16 = 0` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_0 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 0)) ↔ mergedB (8 * j + 0) = true :=
  merged_iff_mergedB_of_entry (entry_0 j hj)

/-- On class `h % 16 = 2` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_1 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 1)) ↔ mergedB (8 * j + 1) = true :=
  merged_iff_mergedB_of_entry (entry_1 j hj)

/-- On class `h % 16 = 4` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_2 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 2)) ↔ mergedB (8 * j + 2) = true :=
  merged_iff_mergedB_of_entry (entry_2 j hj)

/-- On class `h % 16 = 6` below 20000, `Merged` agrees with the scan. -/
theorem merged_iff_class_3 {j : ℕ} (hj : j < 1250) :
    Merged (82 + 576 * (8 * j + 3)) ↔ mergedB (8 * j + 3) = true :=
  merged_iff_mergedB_of_entry (entry_3 j hj)

end CollatzConjecture.MergedMod16Rates
