import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverCounts1a
import Collatz.Community.Ledger.Tranche66R6CoverCounts1b
import Collatz.Community.Ledger.Tranche66R6CoverCounts2a
import Collatz.Community.Ledger.Tranche66R6CoverCounts2b
import Collatz.Community.Ledger.Tranche66R6CoverCounts3a
import Collatz.Community.Ledger.Tranche66R6CoverCounts3b
import Collatz.Community.Ledger.Tranche66R6CoverCounts4a
import Collatz.Community.Ledger.Tranche66R6CoverCounts4b
namespace CollatzConjecture.Tranche66R6Cover
theorem missing_count :
    ((List.range L).filter (fun y =>
      y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res)).length = 16668 := by
  rw [← List.countP_eq_length_filter, ← count_missingMask,
    countBits_eq_countP L missingMask missingMask_lt]
  apply List.countP_congr
  intro y hy
  rw [List.mem_range] at hy
  rw [testBit_missingMask hy]
theorem universe_count :
    ((List.range L).filter (fun y => y % 3 ≠ 0)).length = 3981312 := by
  rw [← List.countP_eq_length_filter, ← count_universeMask,
    countBits_eq_countP L universeMask universeMask_lt]
  apply List.countP_congr
  intro y hy
  rw [List.mem_range] at hy
  rw [testBit_universeMask hy]
theorem missing_class_count {c n : Nat} (hc : c < 36)
    (hcount : countBits L (missingMask &&& classMask c) = n) :
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = c)).length = n := by
  have hlt : missingMask &&& classMask c < 2 ^ L :=
    lt_of_le_of_lt Nat.and_le_left missingMask_lt
  rw [← List.countP_eq_length_filter, ← hcount,
    countBits_eq_countP L _ hlt]
  apply List.countP_congr
  intro y hy
  rw [List.mem_range] at hy
  rw [Nat.testBit_and, testBit_missingMask hy, testBit_classMask hc hy]
  by_cases h1 : y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res <;>
    by_cases h2 : y % 36 = c <;> simp [h1, h2]
end CollatzConjecture.Tranche66R6Cover
